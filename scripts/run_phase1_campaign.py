"""Phase 1 Dual-Arena Frontier Discovery Campaign (25 P61 + Top-60 GameofSloanes Open Cells).

Fuses:
  1. Stage 1 Algebraic / Weyl-Heisenberg / Palais / Weighted Naimark / Drop-1 / Add-1 Seeds
  2. Stage 2a Zero-Header SMEM FP64 sm_89 CUDA Adaptive L-BFGS Wave 1
  3. Stage 2b CPU-Batched AVX-512 Elser RRR (numpy.linalg.eigh, OMP_NUM_THREADS=1)
  4. Stage 2c SMEM FP64 sm_89 CUDA Deep Intensification Wave 2
  5. Stage 3a Pre-Quantization Farkas KKT-Lock (kkt_res <= 1e-10, comp_slack <= 1e-12)
  6. Stage 3b Perturbation-Gated 200-Digit Arb/PSLQ on symmetric / low-rank / P61 winners
  7. Stage 3c Exact BigInt P61 1-ULP Polish (verify_p61) + 100-dps Arb GoS 16-digit .txt/.m export

MUST ONLY be executed after RTX 4070 Ti SUPER quiescence confirmation (Wall #3).
"""

from __future__ import annotations

import argparse
import json
import os
import time
from pathlib import Path
from typing import Any

import numpy as np

from cp_packing.core import (
    analytic_lower_bounds,
    basin_fingerprint,
    basin_hash,
    basins_equivalent,
    connectome_preflight,
    connectome_record_run,
    load_gos_txt,
    max_coherence,
    normalize_cols,
    p61_answer_to_matrix,
    save_gos_matlab,
    save_gos_txt,
    tightness_metrics,
)
from cp_packing.cuda_sm89 import CudaCpPackingEngine
from cp_packing.kkt_cert import (
    KKTResult,
    certify_arb_coherence,
    farkas_kkt_lock,
    perturbation_gated_pslq,
    quantize_and_polish_p61,
)
from cp_packing.rrr_engine import run_rrr_adaptive_search
from cp_packing.seeds import build_seed_bank


def _dedup_top_basins(
    z_arr: np.ndarray,
    mu_arr: np.ndarray,
    max_keep: int = 8,
    tol: float = 1e-5,
) -> list[tuple[np.ndarray, float]]:
    order = np.argsort(mu_arr)
    kept: list[tuple[np.ndarray, float, tuple[np.ndarray, np.ndarray, np.ndarray]]] = []
    for idx in order:
        z_cand = normalize_cols(z_arr[int(idx)])
        mu_cand = float(mu_arr[int(idx)])
        fp = basin_fingerprint(z_cand)
        if any(basins_equivalent(fp, k_fp, tol=tol) for _, _, k_fp in kept):
            continue
        kept.append((z_cand, mu_cand, fp))
        if len(kept) >= max_keep:
            break
    return [(z, m) for z, m, _ in kept]


def _load_all_baselines(repo_root: Path) -> tuple[dict[tuple[int, int], dict], dict[tuple[int, int], dict], dict[tuple[int, int], np.ndarray], list[tuple[int, int]]]:
    p61_snap = json.loads((repo_root / "artifacts" / "baselines" / "P61_snapshot.json").read_text(encoding="utf-8"))
    p61_insts = p61_snap["instances"] if isinstance(p61_snap, dict) and "instances" in p61_snap else p61_snap
    p61_audit = json.loads((repo_root / "artifacts" / "baselines" / "p61_baseline_audit.json").read_text(encoding="utf-8"))
    p61_meta_map = {(int(r["d"]), int(r["n"])): r for r in p61_audit["cells"]}

    p61_by_pair: dict[tuple[int, int], dict] = {}
    base_packings: dict[tuple[int, int], np.ndarray] = {}
    for inst in p61_insts:
        d = int(inst["parameters"]["d"])
        n = int(inst["parameters"]["n"])
        z = p61_answer_to_matrix(inst["answer"])
        p61_by_pair[(d, n)] = {
            "instanceId": inst["instanceId"],
            "scoreStored": int(inst["scoreStored"]),
            "mu_exact": float(p61_meta_map[(d, n)]["mu_exact"]),
            "z": z,
            "raw_answer": inst["answer"],
        }
        base_packings[(d, n)] = z

    gos_audit = json.loads((repo_root / "artifacts" / "baselines" / "gos_baseline_audit.json").read_text(encoding="utf-8"))
    gos_snap_dir = repo_root / "artifacts" / "baselines" / "gameofsloanes_snapshot"
    gos_by_pair: dict[tuple[int, int], dict] = {}
    for row in gos_audit["cells"]:
        d, n = int(row["d"]), int(row["n"])
        gos_by_pair[(d, n)] = row
        if (d, n) not in base_packings and d <= 7:
            txt_path = gos_snap_dir / row["rel_path"]
            if txt_path.exists():
                base_packings[(d, n)] = load_gos_txt(txt_path, d=d, n=n)

    radar = json.loads((repo_root / "artifacts" / "baselines" / "top60_headroom_radar.json").read_text(encoding="utf-8"))
    top60_pairs = [(int(r["d"]), int(r["n"])) for r in radar["top60_open_cells"]]

    # Union of all 25 P61 cells + Top-60 GameofSloanes open cells, sorted by (n, d)
    roster_set = set(p61_by_pair.keys()) | set(top60_pairs)
    roster = sorted(roster_set, key=lambda pair: (pair[1], pair[0]))
    return p61_by_pair, gos_by_pair, base_packings, roster


def _lock_best_candidate(z_cand: np.ndarray, n: int) -> KKTResult:
    max_iters = 110 if n <= 20 else (60 if n <= 35 else 35)
    kkt = farkas_kkt_lock(z_cand, max_slp_iters=max_iters, init_radius=0.03)
    if not kkt.locked and kkt.kkt_res < 1e-4:
        kkt2 = farkas_kkt_lock(kkt.z, max_slp_iters=max(30, max_iters // 2), init_radius=5e-4)
        if (kkt2.locked and not kkt.locked) or (
            kkt2.kkt_res + 1e3 * kkt2.comp_slack < kkt.kkt_res + 1e3 * kkt.comp_slack
        ):
            kkt = kkt2
    return kkt


def run_single_cell(
    eng: CudaCpPackingEngine,
    d: int,
    n: int,
    p61_entry: dict | None,
    gos_entry: dict | None,
    base_packings: dict[tuple[int, int], np.ndarray],
    repo_root: Path,
    seed_offset: int = 0,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261215 + 1009 * d + 37 * n + seed_offset)

    # Determine lower bound and live baseline
    ab = analytic_lower_bounds(d, n)
    mu_lb = float(ab["best_analytic"])
    if gos_entry is not None:
        mu_lb = max(mu_lb, float(gos_entry["effective_lb"]))

    live_gos_mu = float(gos_entry["table_mu"]) if gos_entry is not None else None
    live_gos_parsed = float(gos_entry["parsed_mu"]) if gos_entry is not None else None
    live_p61_mu = float(p61_entry["mu_exact"]) if p61_entry is not None else None
    live_p61_score = int(p61_entry["scoreStored"]) if p61_entry is not None else None

    # Replica budget scaled to cell size for fast, high-recall RTX 4070 Ti SUPER execution
    if n <= 16:
        b_wave1 = 384
        steps_w1 = (180, 220, 260, 300, 300)
        steps_w2 = (220, 300, 360, 360)
        rrr_iters = 450
    elif n <= 32:
        b_wave1 = 256
        steps_w1 = (160, 200, 240, 260, 260)
        steps_w2 = (200, 260, 300, 300)
        rrr_iters = 320
    else:
        b_wave1 = 192
        steps_w1 = (140, 180, 220, 240, 240)
        steps_w2 = (180, 240, 280, 280)
        rrr_iters = 220

    # Stage 1: Diverse Algebraic + Continuation + Warm + Haar Seed Bank
    seed_bank = build_seed_bank(d, n, rng=rng, base_packings=base_packings, total_seeds=b_wave1)
    # Also inject live GoS witness directly if distinct from P61
    gos_snap_dir = repo_root / "artifacts" / "baselines" / "gameofsloanes_snapshot"
    z_gos_live: np.ndarray | None = None
    if gos_entry is not None:
        gp = gos_snap_dir / gos_entry["rel_path"]
        if gp.exists():
            z_gos_live = load_gos_txt(gp, d=d, n=n)
            seed_bank[b_wave1 - 1] = ("gos_live", z_gos_live)
            if b_wave1 > 4:
                noise = rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))
                seed_bank[b_wave1 - 2] = ("gos_live_jitter", normalize_cols(z_gos_live + 1.5e-2 * noise))

    z_seeds = np.stack([z for _, z in seed_bank], axis=0)

    # Stage 2a: SMEM sm_89 CUDA Wave 1
    opt1 = eng.optimize_batch(
        z_seeds,
        beta_schedule=(20.0, 100.0, 500.0, 2000.0, 8000.0),
        steps_schedule=steps_w1,
        allow_optin_96k=True,
    )
    top_w1 = _dedup_top_basins(opt1.all_z, opt1.all_mu, max_keep=12, tol=1e-5)

    # Stage 2b: CPU-Batched AVX-512 Elser RRR
    rrr_inputs = [z for z, _ in top_w1[:8]]
    for k in range(8):
        rrr_inputs.append(z_seeds[min(k * 7, b_wave1 - 1)])
    mu_hint = min(
        x for x in (opt1.best_mu, live_p61_mu, live_gos_parsed) if x is not None
    )
    rrr_res = run_rrr_adaptive_search(
        rrr_inputs,
        d=d,
        mu_lower_bound=mu_lb,
        mu_upper_hint=mu_hint,
        betas=(0.45, 0.65),
        n_iters=rrr_iters,
        eval_every=max(40, rrr_iters // 6),
    )

    # Stage 2c: SMEM sm_89 CUDA Wave 2 Deep Intensification (64 replicas)
    w2_list: list[np.ndarray] = [z for z, _ in top_w1]
    top_rrr = _dedup_top_basins(rrr_res.all_z, rrr_res.all_mu, max_keep=8, tol=1e-5)
    w2_list.extend(z for z, _ in top_rrr)
    if p61_entry is not None:
        w2_list.append(p61_entry["z"])
    if z_gos_live is not None:
        w2_list.append(z_gos_live)
    while len(w2_list) < 64:
        eps = float(rng.choice([2e-4, 1e-3, 5e-3, 2e-2]))
        src = w2_list[len(w2_list) % min(len(w2_list), 10)]
        noise = rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))
        w2_list.append(normalize_cols(src + eps * noise))
    w2_arr = np.stack(w2_list[:64], axis=0)

    opt2 = eng.optimize_batch(
        w2_arr,
        beta_schedule=(250.0, 1200.0, 5000.0, 20000.0),
        steps_schedule=steps_w2,
        allow_optin_96k=True,
    )

    # Gather top distinct candidate basins (also ensure Wave 1 & RRR winners compete)
    all_cands_z = np.concatenate([opt2.all_z, opt1.best_z[None, :, :], rrr_res.best_z[None, :, :]], axis=0)
    all_cands_mu = np.concatenate(
        [opt2.all_mu, np.array([opt1.best_mu, rrr_res.best_mu], dtype=np.float64)]
    )
    distinct_top = _dedup_top_basins(all_cands_z, all_cands_mu, max_keep=2, tol=1e-5)

    # Stage 3a: Pre-Quantization Farkas KKT-Lock on top distinct basins
    best_kkt: KKTResult | None = None
    for z_c, _ in distinct_top:
        kkt_c = _lock_best_candidate(z_c, n=n)
        if best_kkt is None:
            best_kkt = kkt_c
        else:
            # Prefer strictly lower mu (if both locked or mu clearly beats by > 1e-9), else better KKT
            if kkt_c.mu < best_kkt.mu - 1e-10 and (kkt_c.locked or not best_kkt.locked):
                best_kkt = kkt_c
            elif kkt_c.locked and not best_kkt.locked and kkt_c.mu <= best_kkt.mu + 1e-9:
                best_kkt = kkt_c
    assert best_kkt is not None

    # Ensure we never regress behind best known live witness
    if p61_entry is not None and p61_entry["mu_exact"] < best_kkt.mu - 1e-10:
        kkt_live = _lock_best_candidate(p61_entry["z"], n=n)
        if kkt_live.mu < best_kkt.mu:
            best_kkt = kkt_live
    if z_gos_live is not None and live_gos_parsed is not None and live_gos_parsed < best_kkt.mu - 1e-10:
        kkt_g = _lock_best_candidate(z_gos_live, n=n)
        if kkt_g.mu < best_kkt.mu:
            best_kkt = kkt_g

    # Save winning KKT-locked frame for Phase 2 Pillar III benchmarks
    win_dir = repo_root / "artifacts" / "frontier" / "winning_frames"
    win_dir.mkdir(parents=True, exist_ok=True)
    np.save(win_dir / f"{d}x{n}.npy", best_kkt.z)

    # Stage 3b: Inline Perturbation-Gated 200-Digit Arb/PSLQ on tractable P61 / low-rank winners
    pslq_report: dict[str, Any] | None = None
    n_free_est = 2 * d * n - d * d - n
    if best_kkt.locked and n <= 16 and (n_free_est + len(best_kkt.active_pairs)) <= 135:
        pslq_report = perturbation_gated_pslq(best_kkt.z, best_kkt, rng=rng, max_degree=8, max_coeff=10**9)

    # Stage 3c: Exact Grid Certification for P61 and GameofSloanes
    p61_record_info: dict[str, Any] | None = None
    p61_beat = False
    if p61_entry is not None:
        pol = quantize_and_polish_p61(best_kkt.z, d=d, n=n, max_ulp_passes=8)
        assert live_p61_score is not None
        p61_beat = int(pol["score_stored"]) < live_p61_score
        p61_record_info = {
            "instanceId": p61_entry["instanceId"],
            "baseline_scoreStored": live_p61_score,
            "new_scoreStored": int(pol["score_stored"]),
            "score_delta": int(pol["score_stored"]) - live_p61_score,
            "strict_beat": p61_beat,
            "ulp_improvements": int(pol["ulp_improvements"]),
            "exact_mu_sq_str": pol["exact_mu_sq_str"],
            "mu_quantized": float(pol["mu_float"]),
        }
        if p61_beat:
            p61_out_dir = repo_root / "artifacts" / "frontier" / "p61_records"
            p61_out_dir.mkdir(parents=True, exist_ok=True)
            (p61_out_dir / f"P61_{d}x{n}.json").write_text(
                json.dumps(
                    {
                        "instanceId": p61_entry["instanceId"],
                        "parameters": {"d": d, "n": n},
                        "baseline_scoreStored": live_p61_score,
                        "new_scoreStored": int(pol["score_stored"]),
                        "exact_mu_sq_str": pol["exact_mu_sq_str"],
                        "kkt_res": best_kkt.kkt_res,
                        "comp_slack": best_kkt.comp_slack,
                        "answer": pol["answer"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )

    gos_record_info: dict[str, Any] | None = None
    gos_beat = False
    if gos_entry is not None and live_gos_mu is not None:
        # GameofSloanes improvement rule: beat live table_mu in at least the 8th decimal place (>= 1e-8)
        delta_gos = live_gos_mu - best_kkt.mu
        gos_beat = delta_gos >= 1e-8
        arb_cert: dict[str, Any] | None = None
        if gos_beat or (p61_entry is not None):
            arb_cert = certify_arb_coherence(best_kkt.z, dps=100)
        gos_record_info = {
            "table_mu": live_gos_mu,
            "parsed_mu": live_gos_parsed,
            "new_mu": best_kkt.mu,
            "improvement": delta_gos,
            "strict_beat_8dec": gos_beat,
            "arb_100dps": arb_cert,
        }
        if gos_beat:
            gos_out_dir = repo_root / "artifacts" / "frontier" / "gos_records"
            gos_out_dir.mkdir(parents=True, exist_ok=True)
            save_gos_txt(gos_out_dir / f"{d}x{n}_jde.txt", best_kkt.z, decimals=16)
            save_gos_matlab(gos_out_dir / f"{d}x{n}_jde.m", best_kkt.z, var_name=f"F_{d}x{n}", decimals=16)
            # Zero-trust re-parse the exported 16-digit file to verify exact coherence
            z_re = load_gos_txt(gos_out_dir / f"{d}x{n}_jde.txt", d=d, n=n)
            re_mu = max_coherence(z_re)
            gos_record_info["exported_txt_mu"] = re_mu
            gos_record_info["export_drift"] = abs(re_mu - best_kkt.mu)

    tm = tightness_metrics(best_kkt.z)
    elapsed = time.perf_counter() - t0
    cell_rec: dict[str, Any] = {
        "d": d,
        "n": n,
        "in_p61": p61_entry is not None,
        "in_gos": gos_entry is not None,
        "elapsed_sec": elapsed,
        "lbfgs_m": opt1.lbfgs_m,
        "smem_bytes": opt1.smem_bytes,
        "mu_lower_bound": mu_lb,
        "mu_wave1_cuda": opt1.best_mu,
        "mu_rrr_cpu": rrr_res.best_mu,
        "mu_wave2_cuda": opt2.best_mu,
        "mu_kkt_locked": best_kkt.mu,
        "mu_sq_kkt_locked": best_kkt.mu_sq,
        "kkt_res": best_kkt.kkt_res,
        "comp_slack": best_kkt.comp_slack,
        "kkt_locked": best_kkt.locked,
        "active_pair_count": len(best_kkt.active_pairs),
        "total_pairs": n * (n - 1) // 2,
        "tightness": tm,
        "basin_hash": basin_hash(best_kkt.z),
        "pslq": pslq_report,
        "p61": p61_record_info,
        "gos": gos_record_info,
        "epistemic_tier": (
            "Tier2_PSLQ_Verified"
            if (pslq_report and pslq_report.get("accepted"))
            else ("Tier2_KKT_Locked" if best_kkt.locked else "Tier3_Numerical_Frontier")
        ),
    }

    # Incremental checkpoint + fail-open Connectome ledger
    cells_dir = repo_root / "artifacts" / "frontier" / "campaign_cells"
    cells_dir.mkdir(parents=True, exist_ok=True)
    (cells_dir / f"{d}x{n}.json").write_text(json.dumps(cell_rec, indent=2) + "\n", encoding="utf-8", newline="\n")
    connectome_record_run(
        target=f"CP_{d}x{n}",
        method="sm89_lbfgs_rrr_farkas_kkt",
        metrics={
            "mu": best_kkt.mu,
            "kkt_res": best_kkt.kkt_res,
            "comp_slack": best_kkt.comp_slack,
            "kkt_locked": best_kkt.locked,
            "p61_beat": p61_beat,
            "gos_beat": gos_beat,
        },
        Z=best_kkt.z,
        fallback_jsonl=repo_root / "artifacts" / "frontier" / "campaign_ledger.jsonl",
    )
    return cell_rec


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Phase 1 Dual-Arena CP^{d-1} Frontier Campaign")
    parser.add_argument("--force", action="store_true", help="Re-run cells even if checkpoint exists")
    parser.add_argument("--only-p61", action="store_true", help="Run only the 25 P61 cells")
    parser.add_argument("--limit", type=int, default=0, help="Optional cap on number of cells to run")
    args = parser.parse_args()

    if os.environ.get("CUDA_VISIBLE_DEVICES") == "-1":
        raise RuntimeError("Phase 1 requires quiescent sm_89 GPU (CUDA_VISIBLE_DEVICES=-1 is set)")

    # Pin CPU BLAS threads to 1 per Wall #3
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"

    repo_root = Path(__file__).resolve().parent.parent
    connectome_preflight(target="CP_Phase1_DualArena", method="sm89_lbfgs_rrr_farkas_kkt")
    p61_by_pair, gos_by_pair, base_packings, roster = _load_all_baselines(repo_root)
    if args.only_p61:
        roster = [p for p in roster if p in p61_by_pair]
    if args.limit > 0:
        roster = roster[: args.limit]

    cells_dir = repo_root / "artifacts" / "frontier" / "campaign_cells"
    cells_dir.mkdir(parents=True, exist_ok=True)

    results: list[dict[str, Any]] = []
    t_start = time.perf_counter()

    with CudaCpPackingEngine() as eng:
        print(f"Phase 1 Campaign started on {eng.device_name} across {len(roster)} dual-arena cells", flush=True)
        for idx, (d, n) in enumerate(roster, start=1):
            ckpt = cells_dir / f"{d}x{n}.json"
            if ckpt.exists() and not args.force:
                rec = json.loads(ckpt.read_text(encoding="utf-8"))
                results.append(rec)
                # Update base_packings with our winning frame for Drop-1 / Add-1 continuation!
                win_npy = repo_root / "artifacts" / "frontier" / "winning_frames" / f"{d}x{n}.npy"
                if win_npy.exists():
                    base_packings[(d, n)] = np.load(win_npy)
                continue

            rec = run_single_cell(
                eng=eng,
                d=d,
                n=n,
                p61_entry=p61_by_pair.get((d, n)),
                gos_entry=gos_by_pair.get((d, n)),
                base_packings=base_packings,
                repo_root=repo_root,
            )
            results.append(rec)
            # Feed newly discovered winner into base_packings for downstream Add-1/Drop-1 seeds
            win_npy = repo_root / "artifacts" / "frontier" / "winning_frames" / f"{d}x{n}.npy"
            if win_npy.exists():
                z_new = np.load(win_npy)
                if (d, n) not in base_packings or max_coherence(z_new) < max_coherence(base_packings[(d, n)]):
                    base_packings[(d, n)] = z_new

            flags: list[str] = []
            if rec["p61"] and rec["p61"]["strict_beat"]:
                flags.append(f"P61_BEAT({rec['p61']['score_delta']})")
            if rec["gos"] and rec["gos"]["strict_beat_8dec"]:
                flags.append(f"GoS_BEAT(-{rec['gos']['improvement']:.2e})")
            if rec["pslq"] and rec["pslq"].get("accepted"):
                flags.append(f"PSLQ_DEG{rec['pslq']['minpoly_mu_sq']['degree']}:{rec['pslq']['minpoly_mu_sq']['coeffs_asc']}")
            flag_str = " | " + " ".join(flags) if flags else ""
            print(
                f"[{idx:2d}/{len(roster)}] ({d},{n:2d}) mu={rec['mu_kkt_locked']:.9f} "
                f"kkt={rec['kkt_res']:.2e} slack={rec['comp_slack']:.2e} locked={rec['kkt_locked']} "
                f"({rec['elapsed_sec']:.1f}s){flag_str}",
                flush=True,
            )

    total_sec = time.perf_counter() - t_start
    p61_beats = [r for r in results if r["p61"] and r["p61"]["strict_beat"]]
    gos_beats = [r for r in results if r["gos"] and r["gos"]["strict_beat_8dec"]]
    pslq_hits = [r for r in results if r["pslq"] and r["pslq"].get("accepted")]
    locked_cnt = sum(1 for r in results if r["kkt_locked"])

    summary = {
        "total_cells_swept": len(results),
        "p61_cells_swept": sum(1 for r in results if r["in_p61"]),
        "gos_cells_swept": sum(1 for r in results if r["in_gos"]),
        "kkt_locked_count": locked_cnt,
        "p61_strict_beats_count": len(p61_beats),
        "gos_strict_beats_8dec_count": len(gos_beats),
        "pslq_verified_minpoly_count": len(pslq_hits),
        "total_elapsed_sec": total_sec,
        "p61_beats": [
            {
                "d": r["d"],
                "n": r["n"],
                "instanceId": r["p61"]["instanceId"],
                "baseline_scoreStored": r["p61"]["baseline_scoreStored"],
                "new_scoreStored": r["p61"]["new_scoreStored"],
                "delta": r["p61"]["score_delta"],
                "mu_kkt": r["mu_kkt_locked"],
            }
            for r in p61_beats
        ],
        "gos_beats": [
            {
                "d": r["d"],
                "n": r["n"],
                "table_mu": r["gos"]["table_mu"],
                "new_mu": r["gos"]["new_mu"],
                "improvement": r["gos"]["improvement"],
                "kkt_locked": r["kkt_locked"],
            }
            for r in gos_beats
        ],
        "pslq_discoveries": [
            {
                "d": r["d"],
                "n": r["n"],
                "mu_60dps": r["pslq"]["mu_60dps"],
                "minpoly_mu_sq": r["pslq"]["minpoly_mu_sq"],
            }
            for r in pslq_hits
        ],
        "cells": results,
    }
    (repo_root / "artifacts" / "frontier" / "phase1_campaign_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(
        f"\n=== PHASE 1 COMPLETE ({total_sec:.1f}s) ===\n"
        f"Cells swept: {len(results)} | KKT-locked: {locked_cnt}/{len(results)} | "
        f"P61 strict beats: {len(p61_beats)} | GoS beats (>=1e-8): {len(gos_beats)} | "
        f"Perturbation-verified PSLQ minpolys: {len(pslq_hits)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
