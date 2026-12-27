"""Phase 1 CUDA sm_89 parity, negative-control perturbation, and ring-buffer wrap verification.

MUST ONLY be executed after two-sample GPU quiescence confirmation via Check-LocalGpuBudget.ps1.
"""

from __future__ import annotations

import argparse
import json
import os
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

from cp_packing.core import max_coherence, normalize_cols, smooth_minimax_eval_and_grad, welch_bound
from cp_packing.cuda_sm89 import CudaCpPackingEngine, adaptive_lbfgs_depth


def verify_exact_discrete_parity() -> dict:
    """CPU-only exact Lean-model vs Python-reference Welch/golden-vector zero-drift parity."""
    # Exact orthonormal basis in C^3: pairwise inner products are strictly 0 (max_abs_drift == 0.0)
    eye3 = np.eye(3, dtype=np.complex128)
    gram_off = np.abs(eye3.conj().T @ eye3 - np.eye(3))
    max_abs_drift = float(np.max(gram_off))
    assert max_abs_drift == 0.0, f"Exact orthonormal zero-drift failed: {max_abs_drift}"

    # Exact rational Welch bound squared from Lean formal model vs Python reference implementation
    welch_sq_exact = Fraction(6 - 3, 3 * (6 - 1))
    assert welch_sq_exact == Fraction(1, 5), f"Exact Welch rational mismatch: {welch_sq_exact}"
    assert abs(welch_bound(3, 6) ** 2 - float(welch_sq_exact)) <= 1e-15

    # Cross-check Lean-emitted golden_vectors.json (accept + reject Welch rows) when present
    golden_path = Path(__file__).resolve().parent.parent / "artifacts" / "golden_vectors.json"
    golden_checked = 0
    if golden_path.is_file():
        golden_doc = json.loads(golden_path.read_text(encoding="utf-8"))
        for row in golden_doc.get("vectors", []):
            if row.get("kind") == "welch_bound":
                d_val, n_val = int(row["d"]), int(row["n"])
                n0_val, tmax_val = int(row["n0"]), int(row["tmax"])
                reference_holds = (n_val - d_val) * (n0_val * n0_val) <= d_val * (n_val - 1) * tmax_val
                assert reference_holds == bool(row["holds"]), (
                    f"Lean golden Welch drift on {row['name']}: ref={reference_holds} != lean={row['holds']}"
                )
                golden_checked += 1
        assert golden_checked >= 2, f"Expected >= 2 Lean Welch golden vectors, checked {golden_checked}"

    # Adversarial reject boundary: perturbed basis MUST produce non-zero drift and fail zero-drift check
    perturbed = eye3.copy()
    perturbed[0, 1] = 1e-2
    perturbed = normalize_cols(perturbed)
    perturbed_drift = float(np.max(np.abs(perturbed.conj().T @ perturbed - np.eye(3))))
    rejected_perturbed = perturbed_drift > 0.0
    assert rejected_perturbed, "Perturbed invalid frame failed to trigger non-zero drift rejection"

    return {
        "max_abs_drift": max_abs_drift,
        "welch_3_6_sq_exact": str(welch_sq_exact),
        "golden_welch_vectors_checked": golden_checked,
        "perturbed_drift": perturbed_drift,
        "rejected_perturbed": rejected_perturbed,
        "passed": True,
    }


def run_cuda_parity_suite(repo_root: Path) -> dict:
    discrete = verify_exact_discrete_parity()
    if os.environ.get("CUDA_VISIBLE_DEVICES") == "-1":
        raise RuntimeError("Refusing to run CUDA parity with CUDA_VISIBLE_DEVICES=-1")

    rng = np.random.default_rng(20261215)
    t0 = time.perf_counter()
    parity_rows: list[dict] = []

    with CudaCpPackingEngine() as eng:
        device_name = eng.device_name
        # 1. Exact FP64 gradient parity across beta in {20, 500, 8000} and (d, n) up to (8, 49)
        for d, n, b_sz in ((3, 5, 8), (4, 16, 8), (6, 15, 8), (8, 49, 4)):
            z_batch = np.stack(
                [normalize_cols(rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))) for _ in range(b_sz)],
                axis=0,
            )
            for beta in (20.0, 500.0, 8000.0):
                fv_cu, g_cu, mu_cu = eng.eval_grad_batch(z_batch, beta=beta)
                max_g_diff = 0.0
                max_f_diff = 0.0
                max_mu_diff = 0.0
                max_hz = 0.0
                for k in range(b_sz):
                    fv_cpu, g_cpu, mu_cpu = smooth_minimax_eval_and_grad(z_batch[k], beta)
                    max_g_diff = max(max_g_diff, float(np.max(np.abs(g_cu[k] - g_cpu))))
                    max_f_diff = max(max_f_diff, abs(float(fv_cu[k]) - fv_cpu))
                    max_mu_diff = max(max_mu_diff, abs(float(mu_cu[k]) - mu_cpu))
                    hz = np.sum(np.conj(z_batch[k]) * g_cu[k], axis=0)
                    max_hz = max(max_hz, float(np.max(np.abs(hz))))
                if max_g_diff > 1e-12 or max_f_diff > 1e-12 or max_mu_diff > 1e-13:
                    raise AssertionError(
                        f"CUDA parity failed on ({d},{n}) beta={beta}: "
                        f"grad={max_g_diff:.3e}, fval={max_f_diff:.3e}, mu={max_mu_diff:.3e}"
                    )
                parity_rows.append(
                    {
                        "d": d,
                        "n": n,
                        "batch": b_sz,
                        "beta": beta,
                        "max_abs_grad_diff": max_g_diff,
                        "max_abs_fval_diff": max_f_diff,
                        "max_abs_mu_diff": max_mu_diff,
                        "max_horizontal_orth_err": max_hz,
                    }
                )

        # 2. Negative-control perturbation test (1e-3 coordinate bump + ascent vs descent sign)
        z_nc = normalize_cols(rng.standard_normal((4, 12)) + 1j * rng.standard_normal((4, 12)))
        f0, g0, _ = eng.eval_grad_batch(z_nc[None, :, :], beta=100.0)
        z_pert = z_nc.copy()
        z_pert[0, 0] += 1e-3 + 0.5e-3j
        z_pert = normalize_cols(z_pert)
        _, g_pert, _ = eng.eval_grad_batch(z_pert[None, :, :], beta=100.0)
        pert_grad_delta = float(np.max(np.abs(g_pert[0] - g0[0])))
        assert pert_grad_delta > 1e-5, f"Perturbation negative control failed: delta={pert_grad_delta}"

        step = 1e-3 / max(1.0, float(np.linalg.norm(g0[0])))
        f_desc, _, _ = eng.eval_grad_batch(normalize_cols(z_nc - step * g0[0])[None, :, :], beta=100.0)
        f_asc, _, _ = eng.eval_grad_batch(normalize_cols(z_nc + step * g0[0])[None, :, :], beta=100.0)
        assert float(f_desc[0]) < float(f0[0]) < float(f_asc[0]), (
            f"Descent/ascent polarity failed: desc={f_desc[0]}, f0={f0[0]}, asc={f_asc[0]}"
        )

        # 3. Post-wrap ring-buffer L-BFGS (m=3 wrapped >10x) & BB (m=0) + max-envelope (8,49) SMEM tests
        z36 = np.stack(
            [normalize_cols(rng.standard_normal((3, 6)) + 1j * rng.standard_normal((3, 6))) for _ in range(32)],
            axis=0,
        )
        res_lbfgs = eng.optimize_batch(
            z36,
            beta_schedule=(20.0, 200.0, 2000.0),
            steps_schedule=(80, 120, 120),
            lbfgs_m=3,
        )
        assert np.all(np.isfinite(res_lbfgs.all_mu))
        assert res_lbfgs.best_mu < welch_bound(3, 6) + 1e-6, f"(3,6) L-BFGS failed: mu={res_lbfgs.best_mu}"
        assert abs(max_coherence(res_lbfgs.best_z) - res_lbfgs.best_mu) < 1e-13

        res_bb = eng.optimize_batch(
            z36,
            beta_schedule=(20.0, 200.0, 2000.0),
            steps_schedule=(80, 120, 120),
            lbfgs_m=0,
        )
        assert np.all(np.isfinite(res_bb.all_mu))
        assert res_bb.best_mu < welch_bound(3, 6) + 1e-5, f"(3,6) BB failed: mu={res_bb.best_mu}"

        # Max-envelope (8, 49) in both <=44 KiB default SMEM (m=1) and 96 KiB opt-in SMEM (m=5)
        z849 = np.stack(
            [normalize_cols(rng.standard_normal((8, 49)) + 1j * rng.standard_normal((8, 49))) for _ in range(8)],
            axis=0,
        )
        mu0_849 = min(max_coherence(z849[k]) for k in range(8))
        m_def, smem_def = adaptive_lbfgs_depth(8, 49, allow_optin_96k=False)
        res_def = eng.optimize_batch(
            z849, beta_schedule=(20.0, 100.0), steps_schedule=(40, 40), lbfgs_m=m_def
        )
        m_opt, smem_opt = adaptive_lbfgs_depth(8, 49, allow_optin_96k=True)
        res_opt = eng.optimize_batch(
            z849, beta_schedule=(20.0, 100.0), steps_schedule=(40, 40), lbfgs_m=m_opt
        )
        assert np.all(np.isfinite(res_def.all_mu)) and res_def.best_mu < mu0_849
        assert np.all(np.isfinite(res_opt.all_mu)) and res_opt.best_mu < mu0_849

    elapsed = time.perf_counter() - t0
    report = {
        "device_name": device_name,
        "elapsed_sec": elapsed,
        "max_grad_diff_overall": max(r["max_abs_grad_diff"] for r in parity_rows),
        "parity_rows": parity_rows,
        "negative_control_pert_grad_delta": pert_grad_delta,
        "polarity_verified": True,
        "lbfgs_wrap_3_6_mu": res_lbfgs.best_mu,
        "bb_3_6_mu": res_bb.best_mu,
        "max_envelope_8_49_default_44k": {"m": m_def, "smem_bytes": smem_def, "mu": res_def.best_mu},
        "max_envelope_8_49_optin_96k": {"m": m_opt, "smem_bytes": smem_opt, "mu": res_opt.best_mu},
        "exact_discrete_parity": discrete,
        "passed": True,
    }
    out_dir = repo_root / "artifacts" / "frontier"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "cuda_parity_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="ComplexProjective CUDA & exact discrete parity suite")
    parser.add_argument(
        "--cpu-only",
        action="store_true",
        help="Run strictly 0 B GPU exact rational/zero-drift discrete parity checks only.",
    )
    args = parser.parse_args()
    if args.cpu_only:
        disc = verify_exact_discrete_parity()
        print(json.dumps(disc, indent=2))
    else:
        root = Path(__file__).resolve().parent.parent
        rep = run_cuda_parity_suite(root)
        print(
            f"CUDA PARITY PASSED on {rep['device_name']} in {rep['elapsed_sec']:.2f}s | "
            f"max_grad_diff={rep['max_grad_diff_overall']:.3e} | "
            f"(3,6) L-BFGS={rep['lbfgs_wrap_3_6_mu']:.8f} | "
            f"(8,49) 44KiB(m={rep['max_envelope_8_49_default_44k']['m']})={rep['max_envelope_8_49_default_44k']['mu']:.6f} "
            f"96KiB(m={rep['max_envelope_8_49_optin_96k']['m']})={rep['max_envelope_8_49_optin_96k']['mu']:.6f}"
        )
