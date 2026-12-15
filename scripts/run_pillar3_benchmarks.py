"""Phase 2 Strictly CPU-Only Pillar III Native U(1) Phase-Invariant Triple Benchmark Runner.

Enforces Mechanical Wall #3 (CUDA_VISIBLE_DEVICES='-1', 0 B GPU, pinned BLAS threads = 1)
and Phase 2 Ship Gate (0 NaNs, n_boot=5000 over 500 clusters, degenerate cone p < 0.001 on all 3 primary metrics).
"""

from __future__ import annotations

import json
import os
import time
from pathlib import Path

from cp_packing.pillar3_bench import (
    run_mimo_benchmark,
    run_qst_benchmark,
    run_sparse_recovery_benchmark,
)


def main() -> None:
    # Strictly CPU-only Wall #3 enforcement
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"

    repo_root = Path(__file__).resolve().parent.parent
    out_dir = repo_root / "artifacts" / "pillar3"
    out_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    print("[Phase 2 | 0 B GPU] Running Sub-Benchmark 1: Non-Coherent MIMO & Beamforming...", flush=True)
    mimo = run_mimo_benchmark(repo_root, n_clusters=500, syms_per_cluster=20, n_boot=5000)
    (out_dir / "mimo_benchmark.json").write_text(json.dumps(mimo, indent=2) + "\n", encoding="utf-8", newline="\n")
    t1 = time.perf_counter()
    print(
        f"  MIMO done in {t1 - t0:.1f}s | neg_ctrl_passed={mimo['negative_control_passed']} "
        f"(max p={mimo['negative_control_max_p_value_20dB']:.4g})",
        flush=True,
    )

    print("[Phase 2 | 0 B GPU] Running Sub-Benchmark 2: Physical Finite-Shot QST (Conic-Weighted / No-Click)...", flush=True)
    qst = run_qst_benchmark(repo_root, n_clusters=500, n_boot=5000)
    (out_dir / "qst_benchmark.json").write_text(json.dumps(qst, indent=2) + "\n", encoding="utf-8", newline="\n")
    t2 = time.perf_counter()
    print(
        f"  QST done in {t2 - t1:.1f}s | neg_ctrl_passed={qst['negative_control_passed']} "
        f"(max p={qst['negative_control_max_p_value_10k_p085']:.4g})",
        flush=True,
    )

    print("[Phase 2 | 0 B GPU] Running Sub-Benchmark 3: Complex k-Sparse Recovery (OMP + Clarabel BPDN)...", flush=True)
    sparse = run_sparse_recovery_benchmark(repo_root, n_clusters=500, n_boot=5000)
    (out_dir / "sparse_recovery_benchmark.json").write_text(
        json.dumps(sparse, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    t3 = time.perf_counter()
    print(
        f"  Sparse Recovery done in {t3 - t2:.1f}s | neg_ctrl_passed={sparse['negative_control_passed']} "
        f"(omp max p={sparse['negative_control_max_p_value_omp_k2_20dB']:.4g}, "
        f"bpdn max p={sparse['negative_control_max_p_value_bpdn_k2_20dB']:.4g})",
        flush=True,
    )

    all_passed = bool(
        mimo["negative_control_passed"]
        and qst["negative_control_passed"]
        and sparse["negative_control_passed"]
    )
    summary = {
        "gpu_bytes_used": 0,
        "cuda_visible_devices": os.environ["CUDA_VISIBLE_DEVICES"],
        "n_clusters": 500,
        "n_boot": 5000,
        "elapsed_sec": t3 - t0,
        "mimo_elapsed_sec": t1 - t0,
        "qst_elapsed_sec": t2 - t1,
        "sparse_elapsed_sec": t3 - t2,
        "mimo_neg_ctrl_passed": mimo["negative_control_passed"],
        "qst_neg_ctrl_passed": qst["negative_control_passed"],
        "sparse_neg_ctrl_passed": sparse["negative_control_passed"],
        "all_negative_controls_passed_p_lt_001": all_passed,
    }
    (out_dir / "pillar3_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    if not all_passed:
        raise RuntimeError(f"Phase 2 negative control gate FAILED: {summary}")
    print(f"=== PHASE 2 PILLAR III COMPLETE ({t3 - t0:.1f}s, 0 B GPU, ALL 3 NEG CONTROLS p < 0.001) ===", flush=True)


if __name__ == "__main__":
    main()
