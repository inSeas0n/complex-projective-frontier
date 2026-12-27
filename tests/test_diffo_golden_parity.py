"""Diffo (arXiv:2612.15219) Lean-model vs Python exact rational/integer golden parity harness.

Verifies zero-drift transfer (`max_abs_drift == 0.0` and exact `int`/`Fraction` equality)
between the Pure-Init Lean 4.36.0 kernel evaluators (`lean/EmitGoldenVectors.lean` ->
`artifacts/golden_vectors.json`, `lean/ComplexProjective.lean`, `lean/ComplexProjectiveCerts.lean`,
`lean/certs/Cert_Exact_6x48_Zeta42.lean`, `lean/certs/Cert_GoS_*.lean`) and independent exact
Python reference evaluators (`cp_packing.core` + exact integer algebraic ring arithmetic):
  1. Universal harmonic-tensor bounds: Complex Welch (`C1`), Complex Orthoplex, Levenshtein-2 (`C2`).
  2. Classical designs: Hoggar `(8, 64)` SIC-POVM in `Z[i]^8`, Hesse `(3, 9)` SIC-POVM in `Z[omega]^3`,
     and Zauner `(4, 16)` SIC-POVM in `Z[r, s, i]^4`.
  3. Exact cyclotomic discovery: `Z[zeta_42]` `(6, 48)` Gauss-sum AMUB (`mu^2 = 7/36`).
  4. Exact `10^8`-grid BigInt GameofSloanes witness pairs (`4x11`, `7x21`, `3x22`), including
     accept cases and duplicate-line reject cases.
  5. >= 4 planted hard-negative drift mutants proving defective Python reference arithmetic fails
     closed against the Lean-emitted golden vectors.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from cp_packing.core import (
    levenshtein2_bound,
    max_coherence,
    orthoplex_bound,
    welch_bound,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
GOLDEN_VECTORS_PATH = REPO_ROOT / "artifacts" / "golden_vectors.json"
LEAN_DIR = REPO_ROOT / "lean"


# ---------------------------------------------------------------------------
# Independent Exact Python Reference Ring Evaluators (int / Fraction only)
# ---------------------------------------------------------------------------


def _ref_gint_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _ref_gint_conj(a: tuple[int, int]) -> tuple[int, int]:
    return (a[0], -a[1])


def _ref_gint_norm2(a: tuple[int, int]) -> int:
    return a[0] * a[0] + a[1] * a[1]


def _ref_gvec_norm2(u: list[tuple[int, int]]) -> int:
    return sum(_ref_gint_norm2(c) for c in u)


def _ref_gvec_dot(u: list[tuple[int, int]], v: list[tuple[int, int]]) -> tuple[int, int]:
    re_acc, im_acc = 0, 0
    for ui, vi in zip(u, v, strict=True):
        pr, pi = _ref_gint_mul(_ref_gint_conj(ui), vi)
        re_acc += pr
        im_acc += pi
    return (re_acc, im_acc)


def _ref_pauli_coeff(p: int, bit: int) -> tuple[int, int]:
    pm = p % 4
    if pm in (0, 1):
        return (1, 0)
    if pm == 2:
        return (0, -1) if bit == 0 else (0, 1)
    return (1, 0) if bit == 0 else (-1, 0)


def _ref_hoggar64_vec(p: int, *, tamper: bool = False) -> list[tuple[int, int]]:
    fid: list[tuple[int, int]] = [
        (1, 1),
        (1, 0),
        (1, 0),
        (0, 0),
        (1, 0),
        (0, 0),
        (0, 0),
        (0, 1),
    ]
    a, b, c = (p // 16) % 4, (p // 4) % 4, p % 4
    out: list[tuple[int, int]] = []
    for k in range(8):
        b0, b1, b2 = (k // 4) % 2, (k // 2) % 2, k % 2
        f0 = 1 - b0 if a in (1, 2) else b0
        f1 = 1 - b1 if b in (1, 2) else b1
        f2 = 1 - b2 if c in (1, 2) else b2
        k_src = 4 * f0 + 2 * f1 + f2
        ph = _ref_gint_mul(
            _ref_gint_mul(_ref_pauli_coeff(a, b0), _ref_pauli_coeff(b, b1)),
            _ref_pauli_coeff(c, b2),
        )
        val = _ref_gint_mul(ph, fid[k_src])
        if tamper and k == 0:
            val = (val[0] + 1, val[1])
        out.append(val)
    return out


def _ref_eint_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def _ref_eint_conj(x: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - x[1], -x[1])


def _ref_eint_norm2(x: tuple[int, int]) -> int:
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def _ref_hesse9_vec(idx: int, *, tamper: bool = False) -> list[tuple[int, int]]:
    omega = ((1, 0), (0, 1), (-1, -1))
    grp, k = idx // 3, idx % 3
    w = omega[k % 3]
    neg_w = (-w[0], -w[1])
    if grp == 0:
        vec = [(0, 0), (1, 0), neg_w]
    elif grp == 1:
        vec = [neg_w, (0, 0), (1, 0)]
    else:
        vec = [(1, 0), neg_w, (0, 0)]
    if tamper:
        vec[0] = (vec[0][0] + 1, vec[0][1])
    return vec


def _ref_evec3_inner(u: list[tuple[int, int]], v: list[tuple[int, int]]) -> tuple[int, int]:
    a_acc, b_acc = 0, 0
    for ui, vi in zip(u, v, strict=True):
        pa, pb = _ref_eint_mul(_ref_eint_conj(ui), vi)
        a_acc += pa
        b_acc += pb
    return (a_acc, b_acc)


def _ref_ringrs_add(x: list[int], y: list[int]) -> list[int]:
    return [a + b for a, b in zip(x, y, strict=True)]


def _ref_ringrs_sub(x: list[int], y: list[int]) -> list[int]:
    return [a - b for a, b in zip(x, y, strict=True)]


def _ref_ringrs_neg(x: list[int]) -> list[int]:
    return [-a for a in x]


def _ref_ringrs_scale(c: int, x: list[int]) -> list[int]:
    return [c * a for a in x]


def _ref_ringrs_mul(x: list[int], y: list[int]) -> list[int]:
    """Independent polynomial quotient multiplication in Z[r, s] / (r^2 + 2r - 1, s^4 - 4s^2 - 1)."""
    # Basis index idx = 2*j + i corresponds to r^i * s^j for i in {0, 1}, j in {0, 1, 2, 3}.
    poly: dict[tuple[int, int], int] = {}
    for idx_x, cx in enumerate(x):
        if cx == 0:
            continue
        ix, jx = idx_x & 1, idx_x >> 1
        for idx_y, cy in enumerate(y):
            if cy == 0:
                continue
            iy, jy = idx_y & 1, idx_y >> 1
            key = (ix + iy, jx + jy)
            poly[key] = poly.get(key, 0) + cx * cy

    # Reduce r^2 -> 1 - 2*r
    reduced_r: dict[tuple[int, int], int] = {}
    for (ri, sj), coeff in poly.items():
        if ri == 2:
            reduced_r[(0, sj)] = reduced_r.get((0, sj), 0) + coeff
            reduced_r[(1, sj)] = reduced_r.get((1, sj), 0) - 2 * coeff
        else:
            reduced_r[(ri, sj)] = reduced_r.get((ri, sj), 0) + coeff

    # Reduce s^k (k >= 4) via s^4 = 4*s^2 + 1 from highest degree down
    out = [0] * 8
    for ri in (0, 1):
        s_coeffs = [reduced_r.get((ri, sj), 0) for sj in range(7)]
        for deg in range(6, 3, -1):
            c = s_coeffs[deg]
            if c != 0:
                s_coeffs[deg - 2] += 4 * c
                s_coeffs[deg - 4] += c
                s_coeffs[deg] = 0
        for sj in range(4):
            out[2 * sj + ri] = s_coeffs[sj]
    return out


def _ref_zauner4_16_vec(idx: int) -> list[tuple[list[int], list[int]]]:
    zero = [0] * 8
    one = [1, 0, 0, 0, 0, 0, 0, 0]
    r_el = [0, 1, 0, 0, 0, 0, 0, 0]
    s_el = [0, 0, 1, 0, 0, 0, 0, 0]
    rs_el = [0, 0, 0, 1, 0, 0, 0, 0]
    fid: list[tuple[list[int], list[int]]] = [
        (_ref_ringrs_scale(2, one), zero),
        (_ref_ringrs_add(r_el, s_el), _ref_ringrs_neg(_ref_ringrs_add(one, rs_el))),
        (zero, _ref_ringrs_scale(-2, r_el)),
        (_ref_ringrs_sub(r_el, s_el), _ref_ringrs_neg(_ref_ringrs_sub(one, rs_el))),
    ]

    def mul_ipow(k: int, z: tuple[list[int], list[int]]) -> tuple[list[int], list[int]]:
        km = k % 4
        if km == 0:
            return z
        if km == 1:
            return (_ref_ringrs_neg(z[1]), z[0])
        if km == 2:
            return (_ref_ringrs_neg(z[0]), _ref_ringrs_neg(z[1]))
        return (z[1], _ref_ringrs_neg(z[0]))

    p, q = idx // 4, idx % 4
    return [mul_ipow(q * ((j + 4 - p) % 4), fid[(j + 4 - p) % 4]) for j in range(4)]


def _ref_rsc_inner4(
    u: list[tuple[list[int], list[int]]],
    v: list[tuple[list[int], list[int]]],
) -> tuple[list[int], list[int]]:
    acc_re, acc_im = [0] * 8, [0] * 8
    for (ur, ui), (vr, vi) in zip(u, v, strict=True):
        # conj(ur + i*ui) * (vr + i*vi) = (ur*vr + ui*vi) + i*(ur*vi - ui*vr)
        pr = _ref_ringrs_add(_ref_ringrs_mul(ur, vr), _ref_ringrs_mul(ui, vi))
        pi = _ref_ringrs_sub(_ref_ringrs_mul(ur, vi), _ref_ringrs_mul(ui, vr))
        acc_re = _ref_ringrs_add(acc_re, pr)
        acc_im = _ref_ringrs_add(acc_im, pi)
    return (acc_re, acc_im)


def _ref_z7_reduce(raw: list[int]) -> list[int]:
    c6 = raw[6]
    return [raw[k] - c6 for k in range(6)]


def _ref_z7_add(x: list[int], y: list[int]) -> list[int]:
    return [a + b for a, b in zip(x, y, strict=True)]


def _ref_z7_sub(x: list[int], y: list[int]) -> list[int]:
    return [a - b for a, b in zip(x, y, strict=True)]


def _ref_z7_neg(x: list[int]) -> list[int]:
    return [-a for a in x]


def _ref_z7_mul(x: list[int], y: list[int]) -> list[int]:
    raw = [0] * 7
    for i, xi in enumerate(x):
        for j, yj in enumerate(y):
            raw[(i + j) % 7] += xi * yj
    return _ref_z7_reduce(raw)


def _ref_z7_conj(x: list[int]) -> list[int]:
    raw = [0] * 7
    for i, xi in enumerate(x):
        raw[(7 - i) % 7] += xi
    return _ref_z7_reduce(raw)


def _ref_z7_pow(k: int) -> list[int]:
    raw = [0] * 7
    raw[k % 7] = 1
    return _ref_z7_reduce(raw)


def _ref_z42_add(
    x: tuple[list[int], list[int]], y: tuple[list[int], list[int]]
) -> tuple[list[int], list[int]]:
    return (_ref_z7_add(x[0], y[0]), _ref_z7_add(x[1], y[1]))


def _ref_z42_mul(
    x: tuple[list[int], list[int]], y: tuple[list[int], list[int]]
) -> tuple[list[int], list[int]]:
    # (a + b*z6)*(c + d*z6) = (ac - bd) + (ad + bc + bd)*z6 since z6^2 = z6 - 1
    aa = _ref_z7_mul(x[0], y[0])
    ab = _ref_z7_mul(x[0], y[1])
    ba = _ref_z7_mul(x[1], y[0])
    bb = _ref_z7_mul(x[1], y[1])
    return (_ref_z7_sub(aa, bb), _ref_z7_add(_ref_z7_add(ab, ba), bb))


def _ref_z42_conj(x: tuple[list[int], list[int]]) -> tuple[list[int], list[int]]:
    ca, cb = _ref_z7_conj(x[0]), _ref_z7_conj(x[1])
    return (_ref_z7_add(ca, cb), _ref_z7_neg(cb))


def _ref_z42_pow(k7: int, k6: int) -> tuple[list[int], list[int]]:
    u = _ref_z7_pow(k7)
    z = [0] * 6
    m = k6 % 6
    if m == 0:
        return (u, z)
    if m == 1:
        return (z, u)
    if m == 2:
        return (_ref_z7_neg(u), u)
    if m == 3:
        return (_ref_z7_neg(u), z)
    if m == 4:
        return (z, _ref_z7_neg(u))
    return (u, _ref_z7_neg(u))


def _ref_z42_gauss_sum(dt: int, dc: int) -> tuple[list[int], list[int]]:
    prim = (1, 3, 2, 6, 4, 5)
    acc = ([0] * 6, [0] * 6)
    for r, pr in enumerate(prim):
        acc = _ref_z42_add(acc, _ref_z42_pow(dt * pr, dc * r))
    return acc


def _ref_z42_vec48(idx: int) -> list[tuple[list[int], list[int]]]:
    prim = (1, 3, 2, 6, 4, 5)
    one = ([1, 0, 0, 0, 0, 0], [0] * 6)
    zero = ([0] * 6, [0] * 6)
    if idx < 6:
        return [one if r == idx else zero for r in range(6)]
    t = (idx - 6) // 6
    c = (idx - 6) % 6
    return [_ref_z42_pow(t * prim[r], r * c) for r in range(6)]


def _ref_z42_inner48(i: int, j: int) -> tuple[list[int], list[int]]:
    vi, vj = _ref_z42_vec48(i), _ref_z42_vec48(j)
    acc = ([0] * 6, [0] * 6)
    for a, b in zip(vi, vj, strict=True):
        acc = _ref_z42_add(acc, _ref_z42_mul(_ref_z42_conj(a), b))
    return acc


def _load_golden_vectors() -> dict[str, Any]:
    raw = GOLDEN_VECTORS_PATH.read_bytes()
    assert b"\r\n" not in raw, "artifacts/golden_vectors.json must be strictly LF-only"
    return json.loads(raw.decode("utf-8"))


def _assert_exact_parity(observed: Any, lean_expected: Any, *, label: str) -> None:
    assert observed == lean_expected, (
        f"Diffo golden parity drift on {label}: reference={observed!r} != lean={lean_expected!r}"
    )


# ---------------------------------------------------------------------------
# Golden-Vector Parity Tests (Accept & Reject Across All 8 Model Families)
# ---------------------------------------------------------------------------


def test_diffo_golden_vectors_schema_and_balance() -> None:
    """Verify artifacts/golden_vectors.json has >= 16 vectors with both accept and reject cases."""
    doc = _load_golden_vectors()
    vectors = doc["vectors"]
    assert doc["schema_version"] == "complex-projective-frontier-golden-v1"
    assert doc["lean_toolchain"] == "leanprover/lean4:v4.36.0"
    assert len(vectors) == int(doc["vector_count"])
    assert len(vectors) >= 16

    accept_cases = [v for v in vectors if bool(v["expected_accept"])]
    reject_cases = [v for v in vectors if not bool(v["expected_accept"])]
    assert len(accept_cases) >= 12
    assert len(reject_cases) >= 6

    required_kinds = {
        "welch_bound",
        "orthoplex_bound",
        "levenshtein2_bound",
        "hoggar64_sic",
        "hesse9_sic",
        "zauner16_sic",
        "zeta42_gauss_sum",
        "zeta42_6x48_pair",
        "gos_witness_pair",
    }
    observed_kinds = {str(v["kind"]) for v in vectors}
    assert required_kinds <= observed_kinds


def test_diffo_harmonic_bounds_exact_rational_parity() -> None:
    """Verify exact int/Fraction parity on Lean Welch, Orthoplex, and Levenshtein-2 accept+reject vectors."""
    doc = _load_golden_vectors()
    max_abs_drift = 0.0
    checked = 0

    for row in doc["vectors"]:
        kind = row["kind"]
        name = str(row["name"])
        if kind == "welch_bound":
            d, n, n0, tmax = int(row["d"]), int(row["n"]), int(row["n0"]), int(row["tmax"])
            c1_ref = d * tmax - n0 * n0
            lhs_ref = (n - d) * (n0 * n0)
            rhs_ref = d * (n - 1) * tmax
            holds_ref = lhs_ref <= rhs_ref
            _assert_exact_parity(c1_ref, int(row["c1"]), label=f"{name}.c1")
            _assert_exact_parity(lhs_ref, int(row["lhs"]), label=f"{name}.lhs")
            _assert_exact_parity(rhs_ref, int(row["rhs"]), label=f"{name}.rhs")
            _assert_exact_parity(holds_ref, bool(row["holds"]), label=f"{name}.holds")
            _assert_exact_parity(
                Fraction(tmax, n0 * n0) >= Fraction(n - d, d * (n - 1)),
                bool(row["expected_accept"]),
                label=f"{name}.rational_welch",
            )
            assert abs(welch_bound(d, n) ** 2 - float(Fraction(n - d, d * (n - 1)))) <= 1e-15
            max_abs_drift = max(max_abs_drift, float(abs(c1_ref - int(row["c1"]))))
            checked += 1

        elif kind == "orthoplex_bound":
            d, n, n0, tmax = int(row["d"]), int(row["n"]), int(row["n0"]), int(row["tmax"])
            applicable_ref = d * d < n
            lhs_ref = n0 * n0
            rhs_ref = d * tmax
            holds_ref = applicable_ref and (lhs_ref <= rhs_ref)
            _assert_exact_parity(applicable_ref, bool(row["applicable"]), label=f"{name}.applicable")
            _assert_exact_parity(lhs_ref, int(row["lhs"]), label=f"{name}.lhs")
            _assert_exact_parity(rhs_ref, int(row["rhs"]), label=f"{name}.rhs")
            _assert_exact_parity(holds_ref, bool(row["holds"]), label=f"{name}.holds")
            _assert_exact_parity(
                applicable_ref and (Fraction(tmax, n0 * n0) >= Fraction(1, d)),
                bool(row["expected_accept"]),
                label=f"{name}.rational_orthoplex",
            )
            assert abs(orthoplex_bound(d, n) ** 2 - float(Fraction(1, d))) <= 1e-15
            max_abs_drift = max(max_abs_drift, float(abs(lhs_ref - int(row["lhs"]))))
            checked += 1

        elif kind == "levenshtein2_bound":
            d, n, n0, tmax = int(row["d"]), int(row["n"]), int(row["n0"]), int(row["tmax"])
            r_sq = n0 * n0
            c2_ref = (d + 1) * (d + 2) * (tmax * tmax) - 4 * (d + 1) * tmax * r_sq + 2 * (r_sq * r_sq)
            lhs_ref = (2 * n - d * (d + 1)) * r_sq
            rhs_ref = (d + 1) * (n - d) * tmax
            holds_ref = lhs_ref <= rhs_ref
            _assert_exact_parity(c2_ref, int(row["c2"]), label=f"{name}.c2")
            _assert_exact_parity(lhs_ref, int(row["lhs"]), label=f"{name}.lhs")
            _assert_exact_parity(rhs_ref, int(row["rhs"]), label=f"{name}.rhs")
            _assert_exact_parity(holds_ref, bool(row["holds"]), label=f"{name}.holds")
            _assert_exact_parity(
                Fraction(tmax, r_sq) >= Fraction(2 * n - d * (d + 1), (d + 1) * (n - d)),
                bool(row["expected_accept"]),
                label=f"{name}.rational_lev2",
            )
            assert abs(
                levenshtein2_bound(d, n) ** 2
                - float(Fraction(2 * n - d * (d + 1), (d + 1) * (n - d)))
            ) <= 1e-15
            max_abs_drift = max(max_abs_drift, float(abs(c2_ref - int(row["c2"]))))
            checked += 1

    assert checked == 9
    assert max_abs_drift == 0.0


def test_diffo_classical_sic_designs_exact_parity() -> None:
    """Verify exact Python integer-ring recomputation on Hoggar-64, Hesse-9, and Zauner-16."""
    doc = _load_golden_vectors()
    checked = 0

    for row in doc["vectors"]:
        kind = row["kind"]
        name = str(row["name"])
        if kind == "hoggar64_sic":
            p, q, tamper = int(row["p"]), int(row["q"]), bool(row["tampered"])
            vp = _ref_hoggar64_vec(p, tamper=tamper)
            vq = _ref_hoggar64_vec(q, tamper=False)
            np_val = _ref_gvec_norm2(vp)
            nq_val = _ref_gvec_norm2(vq)
            dot_val = _ref_gvec_dot(vp, vq)
            ov_val = _ref_gint_norm2(dot_val)
            valid_ref = np_val == 6 and nq_val == 6 and (ov_val == 36 if p == q else ov_val == 4)
            _assert_exact_parity([[a, b] for a, b in vp], row["vec_p"], label=f"{name}.vec_p")
            _assert_exact_parity([[a, b] for a, b in vq], row["vec_q"], label=f"{name}.vec_q")
            _assert_exact_parity(np_val, int(row["norm2_p"]), label=f"{name}.norm2_p")
            _assert_exact_parity(nq_val, int(row["norm2_q"]), label=f"{name}.norm2_q")
            _assert_exact_parity([dot_val[0], dot_val[1]], row["dot"], label=f"{name}.dot")
            _assert_exact_parity(ov_val, int(row["overlap2"]), label=f"{name}.overlap2")
            _assert_exact_parity(valid_ref, bool(row["valid_sic"]), label=f"{name}.valid_sic")
            if valid_ref and p != q:
                assert Fraction(ov_val, np_val * nq_val) == Fraction(1, 9)
            checked += 1

        elif kind == "hesse9_sic":
            i, j, tamper = int(row["i"]), int(row["j"]), bool(row["tampered"])
            vi = _ref_hesse9_vec(i, tamper=tamper)
            vj = _ref_hesse9_vec(j, tamper=False)
            ni = sum(_ref_eint_norm2(c) for c in vi)
            nj = sum(_ref_eint_norm2(c) for c in vj)
            inn = _ref_evec3_inner(vi, vj)
            ov = _ref_eint_norm2(inn)
            valid_ref = ni == 2 and nj == 2 and (ov == 4 if i == j else ov == 1)
            _assert_exact_parity([[a, b] for a, b in vi], row["vec_i"], label=f"{name}.vec_i")
            _assert_exact_parity([[a, b] for a, b in vj], row["vec_j"], label=f"{name}.vec_j")
            _assert_exact_parity(ni, int(row["norm2_i"]), label=f"{name}.norm2_i")
            _assert_exact_parity(nj, int(row["norm2_j"]), label=f"{name}.norm2_j")
            _assert_exact_parity([inn[0], inn[1]], row["inner"], label=f"{name}.inner")
            _assert_exact_parity(ov, int(row["overlap2"]), label=f"{name}.overlap2")
            _assert_exact_parity(valid_ref, bool(row["valid_sic"]), label=f"{name}.valid_sic")
            if valid_ref and i != j:
                assert Fraction(ov, ni * nj) == Fraction(1, 4)
            checked += 1

        elif kind == "zauner16_sic":
            i, j, scale_f = int(row["i"]), int(row["j"]), int(row["scale_factor"])
            vi = _ref_zauner4_16_vec(i)
            vj = _ref_zauner4_16_vec(j)
            inn_re, inn_im = _ref_rsc_inner4(vi, vj)
            n2 = _ref_ringrs_add(_ref_ringrs_mul(inn_re, inn_re), _ref_ringrs_mul(inn_im, inn_im))
            scaled = _ref_ringrs_scale(scale_f, n2)
            n0 = [12, -12, 0, 0, 4, -4, 0, 0]
            n0_sq = _ref_ringrs_mul(n0, n0)
            valid_ref = (inn_re == n0 and inn_im == [0] * 8) if i == j else (scaled == n0_sq)
            _assert_exact_parity(inn_re, row["inner_re"], label=f"{name}.inner_re")
            _assert_exact_parity(inn_im, row["inner_im"], label=f"{name}.inner_im")
            _assert_exact_parity(n2, row["inner_norm2"], label=f"{name}.inner_norm2")
            _assert_exact_parity(scaled, row["scaled_norm2"], label=f"{name}.scaled_norm2")
            _assert_exact_parity(n0_sq, row["n0_sq"], label=f"{name}.n0_sq")
            _assert_exact_parity(valid_ref, bool(row["valid_sic"]), label=f"{name}.valid_sic")
            checked += 1

    assert checked == 9


def test_diffo_zeta42_and_gos_witnesses_exact_parity() -> None:
    """Verify exact Z[zeta_42] (6, 48) Gauss-sum and BigInt GoS witness accept+reject parity."""
    doc = _load_golden_vectors()
    checked = 0
    max_abs_drift = 0.0

    for row in doc["vectors"]:
        kind = row["kind"]
        name = str(row["name"])
        if kind == "zeta42_gauss_sum":
            dt, dc = int(row["dt"]), int(row["dc"])
            gs = _ref_z42_gauss_sum(dt, dc)
            nsq = _ref_z42_mul(gs, _ref_z42_conj(gs))
            _assert_exact_parity({"a": gs[0], "b": gs[1]}, row["gauss_sum"], label=f"{name}.gauss_sum")
            _assert_exact_parity({"a": nsq[0], "b": nsq[1]}, row["norm_sq"], label=f"{name}.norm_sq")
            _assert_exact_parity(
                nsq == ([int(row["expected_norm_int"]), 0, 0, 0, 0, 0], [0] * 6),
                bool(row["valid"]),
                label=f"{name}.valid",
            )
            checked += 1

        elif kind == "zeta42_6x48_pair":
            i, j, bnum = int(row["i"]), int(row["j"]), int(row["bound_num"])
            inn = _ref_z42_inner48(i, j)
            nsq = _ref_z42_mul(inn, _ref_z42_conj(inn))
            ni = 1 if i < 6 else 6
            nj = 1 if j < 6 else 6
            m = nsq[0][0]
            is_scalar = nsq == ([m, 0, 0, 0, 0, 0], [0] * 6)
            valid_ref = is_scalar and (Fraction(m, ni * nj) <= Fraction(bnum, 36))
            _assert_exact_parity(ni, int(row["norm_i"]), label=f"{name}.norm_i")
            _assert_exact_parity(nj, int(row["norm_j"]), label=f"{name}.norm_j")
            _assert_exact_parity({"a": inn[0], "b": inn[1]}, row["inner"], label=f"{name}.inner")
            _assert_exact_parity({"a": nsq[0], "b": nsq[1]}, row["norm_sq"], label=f"{name}.norm_sq")
            _assert_exact_parity(m, int(row["norm_sq_int"]), label=f"{name}.norm_sq_int")
            _assert_exact_parity(is_scalar, bool(row["is_scalar"]), label=f"{name}.is_scalar")
            _assert_exact_parity(valid_ref, bool(row["valid"]), label=f"{name}.valid")
            checked += 1

        elif kind == "gos_witness_pair":
            vi = [(int(c[0]), int(c[1])) for c in row["vec_i"]]
            vj = [(int(c[0]), int(c[1])) for c in row["vec_j"]]
            ni = _ref_gvec_norm2(vi)
            nj = _ref_gvec_norm2(vj)
            dot_val = _ref_gvec_dot(vi, vj)
            ov = _ref_gint_norm2(dot_val)
            exact_frac = Fraction(int(row["exact_num"]), int(row["exact_den"]))
            gos_table_frac = Fraction(int(row["gos_table_num"]), int(row["gos_table_den"]))
            cert_ok_ref = ni > 0 and nj > 0 and Fraction(ov, ni * nj) <= exact_frac
            beats_ref = exact_frac < gos_table_frac
            _assert_exact_parity(ni, int(row["norm2_i"]), label=f"{name}.norm2_i")
            _assert_exact_parity(nj, int(row["norm2_j"]), label=f"{name}.norm2_j")
            _assert_exact_parity([dot_val[0], dot_val[1]], row["dot"], label=f"{name}.dot")
            _assert_exact_parity(ov, int(row["overlap2"]), label=f"{name}.overlap2")
            _assert_exact_parity(cert_ok_ref, bool(row["cert_ok"]), label=f"{name}.cert_ok")
            _assert_exact_parity(beats_ref, bool(row["beats_table"]), label=f"{name}.beats_table")
            _assert_exact_parity(cert_ok_ref and beats_ref, bool(row["expected_accept"]), label=f"{name}.accept")

            # Cross-check FP64 core.max_coherence on the 2-column sub-frame
            z_pair = np.array(
                [[complex(r, im) for r, im in vi], [complex(r, im) for r, im in vj]],
                dtype=np.complex128,
            ).T
            fp_mu = max_coherence(z_pair)
            exact_mu = math.sqrt(float(Fraction(ov, ni * nj)))
            assert abs(fp_mu - exact_mu) <= 1e-13
            max_abs_drift = max(max_abs_drift, float(abs(ov - int(row["overlap2"]))))
            checked += 1

    assert checked == 7
    assert max_abs_drift == 0.0


def test_diffo_planted_hard_negative_mutants_fail_closed() -> None:
    """Negative controls: >= 4 planted reference-code drift mutants MUST fail closed."""
    doc = _load_golden_vectors()
    by_name = {str(v["name"]): v for v in doc["vectors"]}

    # Planted Mutant 1: defective GInt.mul using +b*d instead of -b*d on real part
    def mutant_gint_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    hoggar_row = by_name["hoggar64_offdiag_p5_q42_accept"]
    vp = [(int(c[0]), int(c[1])) for c in hoggar_row["vec_p"]]
    vq = [(int(c[0]), int(c[1])) for c in hoggar_row["vec_q"]]
    mut_re, mut_im = 0, 0
    for ui, vi in zip(vp, vq, strict=True):
        pr, pi = mutant_gint_mul(_ref_gint_conj(ui), vi)
        mut_re += pr
        mut_im += pi
    with pytest.raises(AssertionError, match="Diffo golden parity drift"):
        _assert_exact_parity(
            [mut_re, mut_im], hoggar_row["dot"], label="planted_mutant_gint_mul_sign"
        )

    # Planted Mutant 2: defective Levenshtein-2 C2 evaluator dropping the factor of 2 on R^2
    lev_row = by_name["lev2_3_14_accept_boundary"]
    d, n0, tmax = int(lev_row["d"]), int(lev_row["n0"]), int(lev_row["tmax"])
    r_sq = n0 * n0
    mutant_c2 = (d + 1) * (d + 2) * (tmax * tmax) - 4 * (d + 1) * tmax * r_sq + (r_sq * r_sq)
    with pytest.raises(AssertionError, match="Diffo golden parity drift"):
        _assert_exact_parity(mutant_c2, int(lev_row["c2"]), label="planted_mutant_c2_coeff")

    # Planted Mutant 3: defective Eisenstein EInt.norm2 dropping cross term -a*b
    hesse_row = by_name["hesse9_tampered_coord_reject"]
    inn_h = (int(hesse_row["inner"][0]), int(hesse_row["inner"][1]))
    mutant_eint_norm2 = inn_h[0] * inn_h[0] + inn_h[1] * inn_h[1]
    with pytest.raises(AssertionError, match="Diffo golden parity drift"):
        _assert_exact_parity(
            mutant_eint_norm2, int(hesse_row["overlap2"]), label="planted_mutant_eint_norm2"
        )

    # Planted Mutant 4: defective Z[zeta_42] multiplication using wrong cyclotomic sign z6^2 = z6 + 1
    z42_row = by_name["zeta42_6x48_gauss_sum_dt1_dc2_accept"]
    gs = (list(z42_row["gauss_sum"]["a"]), list(z42_row["gauss_sum"]["b"]))
    gs_conj = _ref_z42_conj(gs)
    aa = _ref_z7_mul(gs[0], gs_conj[0])
    ab = _ref_z7_mul(gs[0], gs_conj[1])
    ba = _ref_z7_mul(gs[1], gs_conj[0])
    bb = _ref_z7_mul(gs[1], gs_conj[1])
    mutant_nsq = {"a": _ref_z7_add(aa, bb), "b": _ref_z7_add(_ref_z7_add(ab, ba), bb)}
    with pytest.raises(AssertionError, match="Diffo golden parity drift"):
        _assert_exact_parity(mutant_nsq, z42_row["norm_sq"], label="planted_mutant_z42_mul")
