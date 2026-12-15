"""Wave 2 Exhaustive d=3..7 GameofSloanes Sweep (98 Remaining Open Cells -> 100% Coverage).

Runs on quiescent RTX 4070 Ti SUPER (sm_89 NVRTC) + CPU RRR + Clarabel SOCP Farkas KKT-lock,
followed by automatic deep CPU KKT-locking on any newly broken cell not yet locked in Wave 1/2,
and deterministically rebuilds artifacts/frontier/phase1_campaign_summary.json.
"""

from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

from cp_packing.core import connectome_preflight
from cp_packing.cuda_sm89 import CudaCpPackingEngine

sys.path.insert(0, str(Path(__file__).resolve().parent))
from polish_phase1_closure import _deep_kkt_lock, _update_cell_record  # noqa: E402
from run_phase1_campaign import _load_all_baselines, run_single_cell  # noqa: E402


def _rebuild_summary(repo_root: Path, elapsed_extra: float) -> dict[str, Any]:
    summary_path = repo_root / "artifacts" / "frontier" / "phase1_campaign_summary.json"
    prev = json.loads(summary_path.read_text(encoding="utf-8")) if summary_path.exists() else {}
    cells_dir = repo_root / "artifacts" / "frontier" / "campaign_cells"

    all_cells: list[dict[str, Any]] = [
        json.loads(cf.read_text(encoding="utf-8")) for cf in sorted(cells_dir.glob("*.json"))
    ]
    all_cells.sort(key=lambda r: (int(r["n"]), int(r["d"])))

    p61_beats = [
        {
            "d": c["d"],
            "n": c["n"],
            "baseline_score": c["p61"]["baseline_scoreStored"],
            "new_score": c["p61"]["new_scoreStored"],
            "delta": c["p61"]["score_delta"],
        }
        for c in all_cells
        if c.get("p61") and c["p61"].get("strict_beat")
    ]
    # Strict KKT-locked GoS records for PR pack
    gos_beats = [
        {
            "d": c["d"],
            "n": c["n"],
            "table_mu": c["gos"]["table_mu"],
            "new_mu": c["mu_kkt_locked"],
            "improvement": c["gos"]["improvement"],
            "kkt_locked": True,
        }
        for c in all_cells
        if c.get("gos") and c["gos"].get("strict_beat_8dec") and c.get("kkt_locked")
    ]
    tier3_unlocked_gos_beats = [
        {
            "d": c["d"],
            "n": c["n"],
            "table_mu": c["gos"]["table_mu"],
            "new_mu": c["mu_kkt_locked"],
            "improvement": c["gos"]["improvement"],
            "kkt_res": c["kkt_res"],
            "comp_slack": c["comp_slack"],
            "kkt_locked": False,
        }
        for c in all_cells
        if c.get("gos") and c["gos"].get("strict_beat_8dec") and not c.get("kkt_locked")
    ]
    pslq_discoveries = [
        {
            "d": c["d"],
            "n": c["n"],
            "mu_60dps": c["pslq"]["mu_60dps"],
            "minpoly_mu_sq": c["pslq"]["minpoly_mu_sq"],
        }
        for c in all_cells
        if c.get("pslq") and c["pslq"].get("accepted")
    ]

    new_summary = {
        "total_cells_swept": len(all_cells),
        "p61_cells_swept": sum(1 for c in all_cells if c["in_p61"]),
        "gos_cells_swept": sum(1 for c in all_cells if c["in_gos"]),
        "kkt_locked_count": sum(1 for c in all_cells if c["kkt_locked"]),
        "p61_strict_beats_count": len(p61_beats),
        "gos_strict_beats_8dec_count": len(gos_beats),
        "tier3_unlocked_gos_beats_count": len(tier3_unlocked_gos_beats),
        "pslq_verified_minpoly_count": len(pslq_discoveries),
        "total_elapsed_sec": float(prev.get("total_elapsed_sec", 0.0)) + elapsed_extra,
        "p61_beats": p61_beats,
        "gos_beats": gos_beats,
        "tier3_unlocked_gos_beats": tier3_unlocked_gos_beats,
        "pslq_discoveries": pslq_discoveries,
        "cells": all_cells,
    }
    summary_path.write_text(json.dumps(new_summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    return new_summary


def main() -> None:
    if os.environ.get("CUDA_VISIBLE_DEVICES") == "-1":
        raise RuntimeError("Wave 2 requires quiescent sm_89 GPU (CUDA_VISIBLE_DEVICES=-1 is set)")

    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"

    repo_root = Path(__file__).resolve().parent.parent
    connectome_preflight(target="CP_Wave2_98Cell_GoS", method="sm89_lbfgs_rrr_farkas_kkt")
    p61_by_pair, gos_by_pair, base_packings, _ = _load_all_baselines(repo_root)

    # Refresh base_packings with all Phase 1 winning frames so Add-1 / Drop-1 inherits Phase 1 improvements!
    win_dir = repo_root / "artifacts" / "frontier" / "winning_frames"
    for npy in win_dir.glob("*.npy"):
        parts = npy.stem.split("x")
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
            base_packings[(int(parts[0]), int(parts[1]))] = np.load(npy)

    cells_dir = repo_root / "artifacts" / "frontier" / "campaign_cells"
    swept = {
        (int(p.stem.split("x")[0]), int(p.stem.split("x")[1]))
        for p in cells_dir.glob("*.json")
    }

    # Build exact roster of all remaining open d>=3, n<=49 GoS cells (gap > 1e-6)
    wave2_roster: list[tuple[int, int]] = []
    for (d, n), entry in gos_by_pair.items():
        if d < 3 or n > 49 or (d, n) in swept:
            continue
        t_mu = entry.get("table_mu")
        t_lb = entry.get("table_lb")
        if t_mu is not None and t_lb is not None and (float(t_mu) - float(t_lb)) > 1e-6:
            wave2_roster.append((d, n))
    wave2_roster.sort(key=lambda dn: (dn[1], dn[0]))

    t0 = time.perf_counter()
    print(f"[WAVE 2] Sweeping {len(wave2_roster)} remaining open d=3..7 GameofSloanes cells...", flush=True)

    unlocked_new_beats: list[tuple[int, int]] = []
    new_beats_count = 0

    with CudaCpPackingEngine() as eng:
        print(f"[WAVE 2] Engine ready on {eng.device_name}", flush=True)
        for idx, (d, n) in enumerate(wave2_roster, start=1):
            rec = run_single_cell(
                eng=eng,
                d=d,
                n=n,
                p61_entry=p61_by_pair.get((d, n)),
                gos_entry=gos_by_pair.get((d, n)),
                base_packings=base_packings,
                repo_root=repo_root,
                seed_offset=100_000 + idx * 97,
            )
            win_npy = win_dir / f"{d}x{n}.npy"
            if win_npy.exists():
                base_packings[(d, n)] = np.load(win_npy)
            gos_info = rec.get("gos") or {}
            is_beat = bool(gos_info.get("strict_beat_8dec"))
            if is_beat:
                new_beats_count += 1
                if not rec["kkt_locked"]:
                    unlocked_new_beats.append((d, n))
            tag = "NEW-GOS-BEAT" if is_beat else "hold"
            imp = float(gos_info.get("improvement", 0.0))
            print(
                f"  [{idx:02d}/{len(wave2_roster)}] ({d},{n}) {tag:12s} mu={rec['mu_kkt_locked']:.8f} "
                f"(d_gos={imp:+.2e}) kkt={rec['kkt_res']:.1e} locked={rec['kkt_locked']} [{rec['elapsed_sec']:.1f}s]",
                flush=True,
            )

    # CUDA context is now cleanly closed on __exit__! Run CPU-only deep KKT-lock on any unlocked new beats!
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    if unlocked_new_beats:
        print(f"\n[WAVE 2 CLOSURE | 0 B GPU] Deep CPU KKT-locking {len(unlocked_new_beats)} unlocked new GoS beats...", flush=True)
        for d, n in unlocked_new_beats:
            z_cur = np.load(win_dir / f"{d}x{n}.npy")
            kkt = _deep_kkt_lock(z_cur, max_slp=260)
            old_j = json.loads((cells_dir / f"{d}x{n}.json").read_text(encoding="utf-8"))
            if kkt.locked or (
                kkt.mu <= float(old_j["mu_kkt_locked"]) + 1e-9
                and (kkt.kkt_res + kkt.comp_slack) < (float(old_j["kkt_res"]) + float(old_j["comp_slack"]))
            ):
                _update_cell_record(repo_root, d, n, kkt, extra_note="WAVE2_CLOSURE_CPU_KKT_LOCK")
            print(
                f"  ({d},{n}): mu={kkt.mu:.10f}, kkt={kkt.kkt_res:.2e}, slack={kkt.comp_slack:.2e}, locked={kkt.locked}",
                flush=True,
            )

    dt = time.perf_counter() - t0
    summary = _rebuild_summary(repo_root, elapsed_extra=dt)
    print(
        f"\n=== WAVE 2 COMPLETE ({dt:.1f}s) ===\n"
        f"  Total cells swept: {summary['total_cells_swept']} (KKT-locked: {summary['kkt_locked_count']})\n"
        f"  Strict KKT-locked GoS world records (>=1e-8): {summary['gos_strict_beats_8dec_count']}\n"
        f"  Tier-3 unlocked GoS beats (excluded from PR): {summary['tier3_unlocked_gos_beats_count']}\n"
        f"  New beats discovered in Wave 2: {new_beats_count}",
        flush=True,
    )


if __name__ == "__main__":
    main()
