"""Phase 0 unit & zero-trust verification test suite for cp_packing (strictly CPU-only)."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest

from cp_packing.core import (
    analytic_lower_bounds,
    basin_fingerprint,
    basins_equivalent,
    bukh_cox_bound,
    levenshtein2_bound,
    max_coherence,
    normalize_cols,
    orthoplex_bound,
    p61_answer_to_matrix,
    smooth_minimax_eval_and_grad,
    verify_p61,
    welch_bound,
)
from cp_packing.delsarte_lp import verify_and_repair_rational_certificate
from cp_packing.kkt_cert import (
    canonical_gauge_fix,
    certify_arb_coherence,
    farkas_kkt_lock,
    perturbation_gated_pslq,
    quantize_and_polish_p61,
)
from cp_packing.rrr_engine import cpu_riemannian_polish, project_simplex_batch, run_rrr_batch
from cp_packing.seeds import (
    add_one_deepest_hole_seed,
    build_seed_bank,
    drop_one_seeds,
    palais_harmonic_seeds,
    weighted_naimark_complement_seed,
    weyl_heisenberg_seeds,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_smooth_minimax_gradient_finite_diff_and_invariance() -> None:
    rng = np.random.default_rng(20261215)
    d, n = 4, 9
    z = normalize_cols(rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n)))

    for beta in (20.0, 500.0, 8000.0):
        val, grad, _ = smooth_minimax_eval_and_grad(z, beta)
        # Horizontal orthogonality: z_i^* g_i == 0 (both real & imag)
        hz = np.sum(np.conj(z) * grad, axis=0)
        assert float(np.max(np.abs(hz))) < 1e-13

        # Directional finite difference along random horizontal tangent vector V
        v_raw = rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))
        v_tan = v_raw - z * np.sum(np.conj(z) * v_raw, axis=0, keepdims=True)
        v_tan /= float(np.linalg.norm(v_tan))
        eps = 1e-7
        f_plus, _, _ = smooth_minimax_eval_and_grad(normalize_cols(z + eps * v_tan), beta)
        f_minus, _, _ = smooth_minimax_eval_and_grad(normalize_cols(z - eps * v_tan), beta)
        fd = (f_plus - f_minus) / (2.0 * eps)
        ad = float(np.real(np.vdot(grad, v_tan)))
        assert abs(fd - ad) <= 1e-7 * max(1.0, abs(ad))

    # Gauge invariance under U(d) x U(1)^n x S_n
    q, _ = np.linalg.qr(rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)))
    phases = np.exp(1j * rng.uniform(0.0, 2.0 * np.pi, size=n))
    perm = rng.permutation(n)
    z_rot = (q @ z) * phases[None, :]
    z_rot = z_rot[:, perm]
    assert basins_equivalent(basin_fingerprint(z), basin_fingerprint(z_rot), tol=1e-10)


def test_p61_all_25_baselines_and_fault_rejection() -> None:
    snap_path = REPO_ROOT / "artifacts" / "baselines" / "P61_snapshot.json"
    data = json.loads(snap_path.read_text(encoding="utf-8"))
    instances = data["instances"] if isinstance(data, dict) and "instances" in data else data
    assert len(instances) == 25

    for inst in instances:
        d = int(inst["parameters"]["d"])
        n = int(inst["parameters"]["n"])
        ok, msg, score, _ = verify_p61(inst["answer"], d=d, n=n)
        assert ok, f"Failed on ({d},{n}): {msg}"
        assert score == int(inst["scoreStored"])

    # Fault rejection 1: zero column
    bad_zero = {"vectors": [[["0", "0"]] * 3, [["1", "0"], ["0", "0"], ["0", "0"]]]}
    ok_z, _, _, _ = verify_p61(bad_zero, d=3, n=2)
    assert not ok_z

    # Fault rejection 2: > 9 decimal places
    bad_dec = {
        "vectors": [
            [["1", "0"], ["0.1234567891", "0"], ["0", "0"]],
            [["0", "0"], ["1", "0"], ["0", "0"]],
        ]
    }
    ok_d, _, _, _ = verify_p61(bad_dec, d=3, n=2)
    assert not ok_d


def test_analytic_bounds_and_delsarte_deg8_certs() -> None:
    # Exact check on (3, 5) Bukh-Cox > Welch and (3, 14) Levenshtein-2 > Orthoplex
    assert bukh_cox_bound(3, 5) > welch_bound(3, 5) + 5e-3
    assert levenshtein2_bound(3, 14) > orthoplex_bound(3, 14) + 2e-2
    ab = analytic_lower_bounds(3, 14)
    assert abs(ab["bounds"]["levenshtein2"] - np.sqrt(4.0 / 11.0)) < 1e-14

    certs_path = REPO_ROOT / "artifacts" / "delsarte" / "delsarte_deg8_certs.json"
    certs = json.loads(certs_path.read_text(encoding="utf-8"))
    assert int(certs["certified_count"]) >= 15
    assert int(certs["sharpened_vs_gos_table_lb"]) >= 15

    # Zero-trust re-verify flagship certified cells
    from fractions import Fraction

    by_pair = {(int(r["d"]), int(r["n"])): r for r in certs["certified_cells"]}
    for pair in ((3, 14), (3, 21), (3, 39), (4, 41), (4, 49)):
        r = by_pair[pair]
        c_rat = [Fraction(s) for s in r["c_rat_str"]]
        v = verify_and_repair_rational_certificate(
            d=int(r["d"]),
            n=int(r["n"]),
            K=int(r["degree"]),
            tau_frac=Fraction(int(r["tau_num"]), int(r["tau_den"])),
            coeffs_float=[float(x) for x in c_rat],
        )
        assert v is not None and v["certified"]
        assert float(r["mu_lb"]) > float(r["gos_table_lb"])


def test_stage1_seeds_and_weighted_naimark() -> None:
    rng = np.random.default_rng(77)

    # Palais Singer difference set on (4, 7) achieves exact Welch bound 1/sqrt(8)
    pal = palais_harmonic_seeds(4, 7, rng=rng, count=6, trials=200)
    assert len(pal) >= 4
    best_pal = min(max_coherence(z) for z in pal)
    assert abs(best_pal - welch_bound(4, 7)) < 1e-12

    # Weyl-Heisenberg bridging on both n < d^2 and n > d^2
    wh_sub = weyl_heisenberg_seeds(3, 7, rng=rng, count=3)
    wh_sup = weyl_heisenberg_seeds(3, 11, rng=rng, count=3)
    assert all(z.shape == (3, 7) for z in wh_sub)
    assert all(z.shape == (3, 11) for z in wh_sup)

    # Weighted Naimark complement: feasible on balanced (3, 5) -> (2, 5)
    snap_path = REPO_ROOT / "artifacts" / "baselines" / "P61_snapshot.json"
    data = json.loads(snap_path.read_text(encoding="utf-8"))
    instances = data["instances"] if isinstance(data, dict) and "instances" in data else data
    z35 = p61_answer_to_matrix(next(x for x in instances if x["parameters"] == {"d": 3, "n": 5})["answer"])
    z_comp = weighted_naimark_complement_seed(z35)
    assert z_comp is not None and z_comp.shape == (2, 5)
    assert max_coherence(z_comp) < 0.85

    # Infeasible cone cleanly returns None (all vectors nearly equal -> rank-1 cone excludes I_3)
    z_deg = normalize_cols(np.tile(np.array([[1.0], [0.0], [0.0]], dtype=np.complex128), (1, 5)) + 1e-4 * rng.standard_normal((3, 5)))
    assert weighted_naimark_complement_seed(z_deg) is None

    # Drop-1 & Add-1 deepest hole
    dropped = drop_one_seeds(z35, top_k=2)
    assert len(dropped) == 2 and dropped[0].shape == (3, 4)
    added = add_one_deepest_hole_seed(dropped[0], rng=rng, n_starts=16)
    assert added.shape == (3, 5)

    bank = build_seed_bank(3, 5, rng=rng, base_packings={(3, 5): z35}, total_seeds=16)
    assert len(bank) == 16


def test_rrr_engine_and_simplex_projection() -> None:
    v = np.array([[5.0, 2.0, -1.0], [0.1, 0.2, 0.3]], dtype=np.float64)
    p = project_simplex_batch(v, total=6.0)
    assert np.all(p >= -1e-15)
    assert np.allclose(np.sum(p, axis=1), 6.0, atol=1e-12)

    # RRR discovers (3, 6) icosahedron ETF (mu = 1/sqrt(5)) from random complex starts
    rng = np.random.default_rng(1234)
    z0 = np.stack(
        [normalize_cols(rng.standard_normal((3, 6)) + 1j * rng.standard_normal((3, 6))) for _ in range(12)],
        axis=0,
    )
    res = run_rrr_batch(z0, d=3, mu_caps=welch_bound(3, 6), beta=0.55, n_iters=300, eval_every=30)
    z_pol, mu_pol = cpu_riemannian_polish(res.best_z, beta_schedule=(40.0, 300.0, 2000.0), steps_per_stage=80)
    assert mu_pol < welch_bound(3, 6) + 1e-6
    assert z_pol.shape == (3, 6)


def test_farkas_kkt_200dps_pslq_and_p61_polish_on_3_5() -> None:
    snap_path = REPO_ROOT / "artifacts" / "baselines" / "P61_snapshot.json"
    data = json.loads(snap_path.read_text(encoding="utf-8"))
    instances = data["instances"] if isinstance(data, dict) and "instances" in data else data
    inst35 = next(x for x in instances if x["parameters"] == {"d": 3, "n": 5})
    z35 = p61_answer_to_matrix(inst35["answer"])

    rng = np.random.default_rng(999)
    # Perturb slightly and verify Farkas KKT-lock recovers exact (3, 5) stationary point
    z_pert = normalize_cols(z35 + 1e-3 * (rng.standard_normal((3, 5)) + 1j * rng.standard_normal((3, 5))))
    kkt = farkas_kkt_lock(z_pert, max_slp_iters=100)
    assert kkt.locked, f"KKT lock failed: res={kkt.kkt_res}, slack={kkt.comp_slack}"
    assert kkt.kkt_res <= 1e-10
    assert kkt.comp_slack <= 1e-12
    expected_mu_sq = (7.0 - np.sqrt(13.0)) / 18.0
    assert abs(kkt.mu_sq - expected_mu_sq) < 1e-13

    # Canonical gauge fixing preserves coherence
    zf, _ = canonical_gauge_fix(kkt.z)
    assert abs(max_coherence(zf) - kkt.mu) < 1e-14

    # Perturbation-gated 200-digit Arb/PSLQ recovers exact minimal polynomial 9*x^2 - 7*x + 1 = 0
    pslq_res = perturbation_gated_pslq(kkt.z, kkt, rng=rng, max_degree=4)
    assert pslq_res["accepted"], f"PSLQ gate rejected (3,5): {pslq_res}"
    assert pslq_res["minpoly_mu_sq"]["coeffs_asc"] == [1, -7, 9]

    # 100-dps Arb coherence cert
    arb_cert = certify_arb_coherence(kkt.z, dps=100)
    assert arb_cert["interval_radius"] < 1e-90
    assert abs(arb_cert["mu_upper_float"] - np.sqrt(expected_mu_sq)) < 1e-13

    # Exact 9-decimal 1-ULP BigInt P61 polish passes exact verify_p61 within 1e-9 of exact mu
    pol = quantize_and_polish_p61(kkt.z, d=3, n=5, max_ulp_passes=4)
    assert pol["valid"]
    assert abs(pol["mu_float"] - np.sqrt(expected_mu_sq)) < 1e-9
    # Verify exact 1-ULP polish improves a slightly rounded witness
    pol_raw = quantize_and_polish_p61(kkt.z, d=3, n=5, max_ulp_passes=0)
    assert pol["score_stored"] <= pol_raw["score_stored"]


def test_lean_audit_report_passed() -> None:
    audit_path = REPO_ROOT / "artifacts" / "lean" / "lean_audit.json"
    if not audit_path.exists():
        pytest.skip("Run scripts/audit_lean_suite.py first")
    rep = json.loads(audit_path.read_text(encoding="utf-8"))
    assert rep["passed"] is True
    assert rep["negative_controls_verified"] >= 6
    assert "sorryAx" not in rep["axioms_union"]
    assert "Classical.choice" not in rep["axioms_union"]
    assert "Lean.ofReduceBool" not in rep["axioms_union"]
