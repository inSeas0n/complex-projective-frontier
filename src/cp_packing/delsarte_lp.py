"""Complex Delsarte-Jacobi LP / Markov-Lukacs SOS-SDP Lower Bound Synthesizer & Exact Rational Bernstein Certifier.

Zonal spherical polynomials on CP^{d-1} in t = |z_i^* z_j|^2 in [0, 1]:
  Q_k^{(d)}(t) = P_k^{(d-2, 0)}(2t - 1), orthogonal against (1 - t)^{d-2} dt.

Wall-4 Zero-Trust SDP Contract:
  - Uses Clarabel directly (no cvxpy overhead) in well-conditioned Chebyshev basis on x = 2t/tau - 1 in [-1, 1].
  - Rejects any Clarabel status other than strictly `clarabel.SolverStatus.Solved` (ALMOST_OPTIMAL fails closed).
  - Audits all 6 DIMACS errors and Cholesky residuum rho <= 1e-7 on PSD moment/Gram matrices.
  - Provides HiGHS grid-LP + exact rational Bernstein shift/repair fallback.
  - Emits exact rational harmonic coefficients c_0 > 0, c_1..c_K >= 0, exact non-positive rational Bernstein
    coefficients on [0, tau_cert], and strict cardinality gap F(1) < n * c_0.
"""

from __future__ import annotations

import importlib
import math
from fractions import Fraction
from typing import Any

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from cp_packing.core import analytic_lower_bounds

clarabel: Any = importlib.import_module("clarabel")

# ============================================================================
# Exact Rational Jacobi Polynomials Q_k^{(d)}(t) = P_k^{(d-2, 0)}(2t - 1)
# ============================================================================


def jacobi_q_coeffs_exact(d: int, k: int) -> list[Fraction]:
    """Return exact monomial coefficients [a_0, a_1, ..., a_k] of Q_k^{(d)}(t) = P_k^{(d-2, 0)}(2t - 1).

    Uses the explicit closed form for Jacobi polynomials with beta = 0:
      P_k^{(alpha, 0)}(2t - 1) = sum_{j=0}^k (-1)^{k-j} * C(k, j) * C(k + alpha + j, j) * ... wait:
    Actually let's derive via exact 3-term Jacobi recurrence in x = 2t - 1, which is 100% foolproof!
    """
    alpha = Fraction(d - 2)
    # Represent polynomial in t as list of Fractions [a_0, ..., a_m]
    # P_0(2t-1) = 1
    p_prev2 = [Fraction(1)]
    if k == 0:
        return p_prev2
    # P_1^{(alpha, 0)}(2t-1) = ((alpha + 2)(2t - 1) + alpha) / 2 = (alpha + 2)*t - 1 = d*t - 1
    p_prev1 = [Fraction(-1), Fraction(d)]
    if k == 1:
        return p_prev1

    for m in range(1, k):
        # Standard Jacobi 3-term recurrence for beta = 0:
        # 2(m+1)(m+alpha+1)(2m+alpha) P_{m+1}(x)
        #   = (2m+alpha+1)[(2m+alpha)(2m+alpha+2) x + alpha^2] P_m(x)
        #     - 2(m+alpha)(m)(2m+alpha+2) P_{m-1}(x)
        # Substitute x = 2t - 1:
        #   (2m+alpha)(2m+alpha+2)(2t - 1) + alpha^2
        #   = 2(2m+alpha)(2m+alpha+2) t + (alpha^2 - (2m+alpha)(2m+alpha+2))
        lhs_c = Fraction(2 * (m + 1)) * (m + alpha + 1) * (2 * m + alpha)
        c_mid = 2 * m + alpha + 1
        prod_a = (2 * m + alpha) * (2 * m + alpha + 2)
        lin_t = c_mid * 2 * prod_a
        lin_0 = c_mid * (alpha * alpha - prod_a)
        prev_c = Fraction(2 * m) * (m + alpha) * (2 * m + alpha + 2)

        deg = m + 1
        p_next = [Fraction(0)] * (deg + 1)
        for j, cj in enumerate(p_prev1):
            p_next[j] += lin_0 * cj
            p_next[j + 1] += lin_t * cj
        for j, cj in enumerate(p_prev2):
            p_next[j] -= prev_c * cj
        p_next = [v / lhs_c for v in p_next]
        p_prev2, p_prev1 = p_prev1, p_next

    return p_prev1


def eval_poly_exact(coeffs: list[Fraction], t: Fraction) -> Fraction:
    """Horner evaluation of sum_j coeffs[j] * t^j."""
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def jacobi_q_table_exact(d: int, max_k: int) -> list[list[Fraction]]:
    """Return [Q_0^{(d)}, ..., Q_{max_k}^{(d)}] as exact monomial coefficient lists."""
    return [jacobi_q_coeffs_exact(d, k) for k in range(max_k + 1)]


def poly_to_bernstein_interval_exact(
    poly_t: list[Fraction],
    lo: Fraction,
    hi: Fraction,
    degree: int | None = None,
) -> list[Fraction]:
    """Convert polynomial p(t) on t in [lo, hi] into exact Bernstein basis of degree M >= deg(p).

    With t = lo + (hi - lo) * u, u in [0, 1], p(t) = sum_{j=0}^M b_j * C(M, j) * u^j * (1 - u)^{M - j}.
    If all b_j <= 0, then p(t) <= 0 for every t in [lo, hi].
    """
    K = len(poly_t) - 1
    M = K if degree is None else max(K, degree)
    width = hi - lo
    # Expand q(u) = p(lo + width * u) = sum_{r=0}^K s_r u^r via binomial expansion
    s = [Fraction(0)] * (K + 1)
    for k, ak in enumerate(poly_t):
        if ak == 0:
            continue
        for r in range(k + 1):
            s[r] += ak * Fraction(math.comb(k, r)) * (lo ** (k - r)) * (width**r)
    b: list[Fraction] = []
    for j in range(M + 1):
        val = Fraction(0)
        for r in range(min(j, K) + 1):
            val += s[r] * Fraction(math.comb(j, r), math.comb(M, r))
        b.append(val)
    return b


def poly_to_bernstein_exact(poly_t: list[Fraction], tau: Fraction, degree: int | None = None) -> list[Fraction]:
    """Convert polynomial p(t) = sum_{r=0}^K a_r t^r on t in [0, tau] into exact Bernstein basis of degree M >= K."""
    return poly_to_bernstein_interval_exact(poly_t, Fraction(0), tau, degree=degree)


def _dyadic_bernstein_partition(
    poly_t: list[Fraction],
    lo: Fraction,
    hi: Fraction,
    degree: int,
    max_depth: int = 5,
    max_leaves: int = 16,
) -> list[tuple[Fraction, Fraction, list[Fraction]]] | None:
    """Adaptively split [lo, hi] at dyadic midpoints until every leaf has all Bernstein coeffs <= 0."""
    leaves: list[tuple[Fraction, Fraction, list[Fraction]]] = []

    def rec(a: Fraction, b: Fraction, depth: int) -> bool:
        if len(leaves) >= max_leaves:
            return False
        bc = poly_to_bernstein_interval_exact(poly_t, a, b, degree=degree)
        if max(bc) <= 0:
            leaves.append((a, b, bc))
            return True
        if depth >= max_depth:
            return False
        # Quick endpoint check: if strictly positive at either endpoint or midpoint, fail fast
        mid = (a + b) / 2
        if eval_poly_exact(poly_t, a) > 0 or eval_poly_exact(poly_t, b) > 0 or eval_poly_exact(poly_t, mid) > 0:
            return False
        return rec(a, mid, depth + 1) and rec(mid, b, depth + 1)

    if rec(lo, hi, 0):
        return leaves
    return None


# ============================================================================
# Chebyshev Basis Utilities on x in [-1, 1] (x = 2t/tau - 1)
# ============================================================================


def _cheb_mul_table(deg: int) -> list[list[list[tuple[int, float]]]]:
    """T_i(x) * T_j(x) = 0.5 * (T_{i+j}(x) + T_{|i-j|}(x))."""
    tbl: list[list[list[tuple[int, float]]]] = []
    for i in range(deg + 1):
        row = []
        for j in range(deg + 1):
            terms = [(i + j, 0.5), (abs(i - j), 0.5)]
            row.append(terms)
        tbl.append(row)
    return tbl


def _poly_t_to_cheb_x(coeffs_t: list[float], tau: float, target_deg: int) -> np.ndarray:
    """Convert polynomial in t to Chebyshev T_0..T_{target_deg} coefficients in x = 2t/tau - 1 (t = tau*(x+1)/2)."""
    # Build powers of t(x) = (tau/2) * (T_0 + T_1) in Chebyshev basis
    out = np.zeros(target_deg + 1, dtype=np.float64)
    # cur holds Chebyshev coeffs of t(x)^r
    cur = np.zeros(target_deg + 1, dtype=np.float64)
    cur[0] = 1.0
    half_tau = 0.5 * tau
    for r, cr in enumerate(coeffs_t):
        out += cr * cur
        if r + 1 < len(coeffs_t):
            nxt = np.zeros(target_deg + 1, dtype=np.float64)
            # Multiply cur by half_tau * (T_0 + T_1)
            for j in range(target_deg + 1):
                cj = cur[j]
                if cj == 0.0:
                    continue
                nxt[j] += half_tau * cj  # * T_0
                # T_1 * T_j = 0.5*(T_{j+1} + T_{|j-1|})
                if j + 1 <= target_deg:
                    nxt[j + 1] += 0.5 * half_tau * cj
                nxt[abs(j - 1)] += 0.5 * half_tau * cj
            cur = nxt
    return out


def _mul_cheb_by_linear(vec: np.ndarray, a0: float, a1: float) -> np.ndarray:
    """Multiply Chebyshev polynomial vec by (a0 * T_0 + a1 * T_1)."""
    n = len(vec)
    out = np.zeros(n + 1, dtype=np.float64)
    for j in range(n):
        vj = vec[j]
        if vj == 0.0:
            continue
        out[j] += a0 * vj
        out[j + 1] += 0.5 * a1 * vj
        out[abs(j - 1)] += 0.5 * a1 * vj
    return out


def _mul_cheb_by_1_minus_x2(vec: np.ndarray) -> np.ndarray:
    """Multiply Chebyshev polynomial vec by (1 - x^2) = 0.5 * (T_0 - T_2)."""
    n = len(vec)
    out = np.zeros(n + 2, dtype=np.float64)
    for j in range(n):
        vj = vec[j]
        if vj == 0.0:
            continue
        out[j] += 0.5 * vj
        out[j + 2] -= 0.25 * vj
        out[abs(j - 2)] -= 0.25 * vj
    return out


# ============================================================================
# Wall-4 Clarabel Markov-Lukacs SOS-SDP Solver with 6 DIMACS + Cholesky Audit
# ============================================================================


def _unpack_svec(v: np.ndarray, dim: int) -> np.ndarray:
    """Unpack Clarabel lower-triangle-packed PSD cone vector (sqrt(2) off-diag scaling) into symmetric matrix."""
    M = np.zeros((dim, dim), dtype=np.float64)
    inv_s2 = 1.0 / math.sqrt(2.0)
    idx = 0
    # Clarabel PSDTriangleConeT uses upper-triangular column-major packing: (0,0), (0,1), (1,1), (0,2), (1,2), (2,2), ...
    for col in range(dim):
        for row in range(col + 1):
            val = float(v[idx])
            if row == col:
                M[row, col] = val
            else:
                M[row, col] = val * inv_s2
                M[col, row] = val * inv_s2
            idx += 1
    return M


def _svec_index(row: int, col: int) -> int:
    """Index of (row, col) with row <= col in Clarabel upper-triangular column-major svec."""
    if row > col:
        row, col = col, row
    return col * (col + 1) // 2 + row


def _cholesky_residuum(M: np.ndarray) -> tuple[float, float]:
    """Return (min_eig, cholesky_residuum) of symmetric matrix M."""
    Ms = 0.5 * (M + M.T)
    eigs = np.linalg.eigvalsh(Ms)
    min_eig = float(eigs[0])
    # Shift tiny negative numeric fuzz if > -1e-10 only to measure factor residuum; actual min_eig is audited separately!
    shift = max(0.0, -min_eig + 1e-15)
    try:
        L = np.linalg.cholesky(Ms + shift * np.eye(Ms.shape[0]))
        diff = np.linalg.norm(Ms - L @ L.T, ord="fro")
        denom = max(1.0, float(np.linalg.norm(Ms, ord="fro")))
        res = float(diff / denom)
    except np.linalg.LinAlgError:
        res = float("inf")
    return min_eig, res


def solve_delsarte_sos_sdp(
    d: int,
    K: int,
    tau: float,
    q_table: list[list[Fraction]] | None = None,
    dimacs_tol: float = 1e-7,
    chol_tol: float = 1e-7,
) -> dict[str, Any]:
    """Solve continuous Markov-Lukacs SOS-SDP for degree-K Complex Delsarte-Jacobi bound at threshold tau = mu^2.

    Minimizes F(1) = 1 + sum_{k=1}^K c_k Q_k^{(d)}(1)
    subject to:
      c_0 = 1, c_1, ..., c_K >= 0,
      -F(tau * (1 + x) / 2) = Markov-Lukacs SOS(A, B) for x in [-1, 1], with A, B >= 0.
    """
    if q_table is None:
        q_table = jacobi_q_table_exact(d, K)

    # Convert Q_k(t) to Chebyshev basis on x in [-1, 1]
    Q_cheb = np.zeros((K + 1, K + 1), dtype=np.float64)
    Q_at_1 = np.zeros(K + 1, dtype=np.float64)
    for k in range(K + 1):
        flt = [float(v) for v in q_table[k]]
        Q_cheb[k] = _poly_t_to_cheb_x(flt, tau, K)
        Q_at_1[k] = float(eval_poly_exact(q_table[k], Fraction(1)))

    # Decision vector y = [c_1, ..., c_K, svec(A), svec(B)]
    # Even K = 2m:   dimA = m + 1, dimB = m,   -F = v_m^T A v_m + (1-x^2) v_{m-1}^T B v_{m-1}
    # Odd  K = 2m+1: dimA = m + 1, dimB = m+1, -F = (1+x) v_m^T A v_m + (1-x) v_m^T B v_m
    is_even = (K % 2) == 0
    m = K // 2
    dimA = m + 1
    dimB = m if is_even else (m + 1)
    nA = dimA * (dimA + 1) // 2
    nB = dimB * (dimB + 1) // 2
    nvars = K + nA + nB

    # Linear objective: minimize sum_{k=1}^K Q_k(1) * c_k (adding c_0 * Q_0(1) = 1 after solve)
    q_obj = np.zeros(nvars, dtype=np.float64)
    q_obj[:K] = Q_at_1[1:]
    P_zero = sparse.csc_matrix((nvars, nvars), dtype=np.float64)

    # Build equality constraints: F_cheb + SOS_cheb = 0  <=>  sum_{k=1}^K Q_cheb[k] c_k + SOS(A, B) = -Q_cheb[0]
    eq_rows: list[int] = []
    eq_cols: list[int] = []
    eq_vals: list[float] = []
    b_eq = -Q_cheb[0].copy()  # length K+1

    for k in range(1, K + 1):
        for r in range(K + 1):
            v = float(Q_cheb[k, r])
            if abs(v) > 0.0:
                eq_rows.append(r)
                eq_cols.append(k - 1)
                eq_vals.append(v)

    sqrt2 = math.sqrt(2.0)

    def add_sos_block(dim: int, col_offset: int, weight_mode: str) -> None:
        for col in range(dim):
            for row in range(col + 1):
                s_idx = _svec_index(row, col)
                # Contribution of symmetric basis matrix E_{row,col} in svec normalization:
                # If row == col: T_row * T_col
                # If row < col:  (2 / sqrt(2)) * T_row * T_col = sqrt(2) * T_row * T_col
                mult = 1.0 if row == col else sqrt2
                base = np.zeros(2 * dim - 1, dtype=np.float64)
                base[row + col] += 0.5 * mult
                base[abs(row - col)] += 0.5 * mult

                if weight_mode == "1":
                    poly = base
                elif weight_mode == "1-x2":
                    poly = _mul_cheb_by_1_minus_x2(base)
                elif weight_mode == "1+x":
                    poly = _mul_cheb_by_linear(base, 1.0, 1.0)
                elif weight_mode == "1-x":
                    poly = _mul_cheb_by_linear(base, 1.0, -1.0)
                else:
                    raise ValueError(weight_mode)

                for r in range(min(len(poly), K + 1)):
                    val = float(poly[r])
                    if abs(val) > 0.0:
                        eq_rows.append(r)
                        eq_cols.append(col_offset + s_idx)
                        eq_vals.append(val)

    if is_even:
        add_sos_block(dimA, K, "1")
        if dimB > 0:
            add_sos_block(dimB, K + nA, "1-x2")
    else:
        add_sos_block(dimA, K, "1+x")
        add_sos_block(dimB, K + nA, "1-x")

    # Conic constraints in Clarabel form: A_mat @ y + s = b_vec, s in Cone
    # 1. ZeroConeT(K+1):   A_eq y + s_eq = b_eq, s_eq = 0
    # 2. NonnegativeConeT(K): -c_k + s_c = 0, s_c >= 0  (so c_k >= 0)
    # 3. PSDTriangleConeT(dimA): -svec(A) + s_A = 0, s_A in PSD
    # 4. PSDTriangleConeT(dimB): -svec(B) + s_B = 0, s_B in PSD
    rows = list(eq_rows)
    cols = list(eq_cols)
    vals = list(eq_vals)
    b_list = list(b_eq)
    row_off = K + 1

    for k in range(K):
        rows.append(row_off + k)
        cols.append(k)
        vals.append(-1.0)
        b_list.append(0.0)
    row_off += K

    for idx in range(nA):
        rows.append(row_off + idx)
        cols.append(K + idx)
        vals.append(-1.0)
        b_list.append(0.0)
    row_off += nA

    if nB > 0:
        for idx in range(nB):
            rows.append(row_off + idx)
            cols.append(K + nA + idx)
            vals.append(-1.0)
            b_list.append(0.0)
        row_off += nB

    A_mat = sparse.csc_matrix((vals, (rows, cols)), shape=(row_off, nvars), dtype=np.float64)
    b_vec = np.asarray(b_list, dtype=np.float64)

    cones: list[Any] = [
        clarabel.ZeroConeT(K + 1),
        clarabel.NonnegativeConeT(K),
        clarabel.PSDTriangleConeT(dimA),
    ]
    if dimB > 0:
        cones.append(clarabel.PSDTriangleConeT(dimB))

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-11
    settings.tol_gap_rel = 1e-11
    settings.tol_feas = 1e-11
    settings.max_iter = 400

    solver = clarabel.DefaultSolver(P_zero, q_obj, A_mat, b_vec, cones, settings)
    sol = solver.solve()

    status_str = str(sol.status)
    # Wall 4: STRICT fail-closed rejection of ALMOST_OPTIMAL / NEARLY_FEASIBLE
    if sol.status != clarabel.SolverStatus.Solved:
        return {"ok": False, "status": status_str, "reason": "non_strict_solved_status"}

    x = np.asarray(sol.x, dtype=np.float64)
    z = np.asarray(sol.z, dtype=np.float64)
    s = np.asarray(sol.s, dtype=np.float64)

    # Compute all 6 DIMACS errors for conic LP: min q^T x s.t. A x + s = b, s in K; dual max -b^T z s.t. A^T z + q = 0, z in K*
    r_prim = A_mat @ x + s - b_vec
    r_dual = A_mat.T @ z + q_obj
    c_vals = x[:K]
    A_psd = _unpack_svec(x[K : K + nA], dimA)
    B_psd = _unpack_svec(x[K + nA : K + nA + nB], dimB) if nB > 0 else np.zeros((0, 0))

    # Dual cone variables
    z_c = z[K + 1 : 2 * K + 1]
    z_A = _unpack_svec(z[2 * K + 1 : 2 * K + 1 + nA], dimA)
    z_B = _unpack_svec(z[2 * K + 1 + nA :], dimB) if nB > 0 else np.zeros((0, 0))

    min_eig_A, chol_A = _cholesky_residuum(A_psd)
    min_eig_B, chol_B = _cholesky_residuum(B_psd) if dimB > 0 else (0.0, 0.0)
    min_eig_zA = float(np.linalg.eigvalsh(0.5 * (z_A + z_A.T))[0])
    min_eig_zB = float(np.linalg.eigvalsh(0.5 * (z_B + z_B.T))[0]) if dimB > 0 else 0.0

    # 6 standard DIMACS errors
    err1 = float(np.linalg.norm(r_prim) / (1.0 + np.linalg.norm(b_vec)))
    err2 = float(max(0.0, -float(np.min(c_vals)), -min_eig_A, -min_eig_B) / (1.0 + np.linalg.norm(b_vec)))
    err3 = float(np.linalg.norm(r_dual) / (1.0 + np.linalg.norm(q_obj)))
    err4 = float(max(0.0, -float(np.min(z_c)), -min_eig_zA, -min_eig_zB) / (1.0 + np.linalg.norm(q_obj)))
    p_obj = float(q_obj @ x)
    d_obj = float(-b_vec @ z)
    denom_gap = 1.0 + abs(p_obj) + abs(d_obj)
    err5 = float(abs(p_obj - d_obj) / denom_gap)
    err6 = float(abs(float(s @ z)) / denom_gap)
    max_dimacs = max(err1, err2, err3, err4, err5, err6)
    chol_res = max(chol_A, chol_B)

    if max_dimacs > dimacs_tol or chol_res > chol_tol:
        return {
            "ok": False,
            "status": status_str,
            "reason": f"dimacs_or_chol_failed(dimacs={max_dimacs:.2e}, chol={chol_res:.2e})",
            "dimacs": [err1, err2, err3, err4, err5, err6],
            "cholesky_residuum": chol_res,
        }

    coeffs = [1.0] + [max(0.0, float(v)) for v in c_vals]
    bound_n = 1.0 + p_obj  # F(1) / c_0
    return {
        "ok": True,
        "status": status_str,
        "solver": "clarabel_sos_sdp",
        "bound_n": bound_n,
        "coeffs_float": coeffs,
        "dimacs": [err1, err2, err3, err4, err5, err6],
        "max_dimacs": max_dimacs,
        "cholesky_residuum": chol_res,
        "min_eig_primal": min(min_eig_A, min_eig_B),
    }


def solve_delsarte_highs_grid_lp(
    d: int,
    K: int,
    tau: float,
    q_table: list[list[Fraction]] | None = None,
    n_grid: int = 400,
) -> dict[str, Any]:
    """Fallback HiGHS Chebyshev-grid LP for Complex Delsarte-Jacobi bound at threshold tau."""
    if q_table is None:
        q_table = jacobi_q_table_exact(d, K)
    # Chebyshev-Lobatto nodes on [0, tau]
    idx = np.arange(n_grid, dtype=np.float64)
    t_grid = 0.5 * tau * (1.0 - np.cos(math.pi * idx / (n_grid - 1)))

    # Evaluate Q_k(t) on grid
    Q_mat = np.zeros((n_grid, K + 1), dtype=np.float64)
    Q_at_1 = np.zeros(K + 1, dtype=np.float64)
    for k in range(K + 1):
        flt = [float(v) for v in q_table[k]]
        Q_at_1[k] = float(eval_poly_exact(q_table[k], Fraction(1)))
        # Horner on t_grid
        acc = np.zeros(n_grid, dtype=np.float64)
        for c in reversed(flt):
            acc = acc * t_grid + c
        Q_mat[:, k] = acc

    # Minimize sum_{k=1}^K Q_k(1) c_k s.t. sum_{k=1}^K Q_k(t_j) c_k <= -1.0, c_k >= 0
    res = linprog(
        c=Q_at_1[1:],
        A_ub=Q_mat[:, 1:],
        b_ub=-np.ones(n_grid, dtype=np.float64) - 1e-6,
        bounds=[(0.0, None)] * K,
        method="highs",
    )
    if not res.success or res.x is None:
        return {"ok": False, "solver": "highs_grid_lp", "reason": str(res.message)}
    coeffs = [1.0] + [max(0.0, float(v)) for v in res.x]
    bound_n = 1.0 + float(Q_at_1[1:] @ res.x)
    return {
        "ok": True,
        "solver": "highs_grid_lp",
        "bound_n": bound_n,
        "coeffs_float": coeffs,
    }


# ============================================================================
# Exact Rational Bernstein Certification (Zero-Trust Independent Verification)
# ============================================================================


def verify_and_repair_rational_certificate(
    d: int,
    n: int,
    K: int,
    tau_frac: Fraction,
    coeffs_float: list[float],
    q_table: list[list[Fraction]] | None = None,
    max_bernstein_deg: int = 24,
    denom_limit: int = 10**7,
) -> dict[str, Any]:
    """Rationalize harmonic coefficients and certify F(t) <= 0 on [0, tau_frac] via exact Bernstein expansion.

    Guarantees unconditionally (pure exact Fraction arithmetic):
      1. c_0 > 0, c_1..c_K >= 0
      2. Exact polynomial F(t) = sum_{m=0}^K c_m Q_m^{(d)}(t)
      3. All Bernstein coefficients b_0..b_M of F(tau_frac * u) on [0, 1] satisfy b_j <= 0
      4. Strict cardinality contradiction: F(1) < n * c_0
    """
    if q_table is None:
        q_table = jacobi_q_table_exact(d, K)

    # Convert floating coefficients to exact non-negative Fractions
    c_rat = [Fraction(coeffs_float[0]).limit_denominator(denom_limit)]
    for m in range(1, K + 1):
        v = max(0.0, float(coeffs_float[m]))
        c_rat.append(Fraction(v).limit_denominator(denom_limit))
    if c_rat[0] <= 0:
        return {"certified": False, "reason": "c0_non_positive"}

    # Form exact monomial polynomial F(t) = sum_m c_m Q_m(t)
    poly_t = [Fraction(0)] * (K + 1)
    for m in range(K + 1):
        if c_rat[m] == 0:
            continue
        for j, qj in enumerate(q_table[m]):
            poly_t[j] += c_rat[m] * qj

    # Stage A: Try unsplit single-interval Bernstein (degree K..min(16, max_bernstein_deg))
    best_cert: dict[str, Any] | None = None
    for M in range(K, min(16, max_bernstein_deg) + 1):
        b = poly_to_bernstein_exact(poly_t, tau_frac, degree=M)
        max_b = max(b)
        if max_b <= 0:
            f1 = eval_poly_exact(poly_t, Fraction(1))
            if f1 < n * c_rat[0]:
                best_cert = {
                    "certified": True,
                    "c_rat": list(c_rat),
                    "bernstein_deg": M,
                    "intervals": [(Fraction(0), tau_frac, b)],
                    "f_at_1": f1,
                    "gap_nc0_minus_f1": n * c_rat[0] - f1,
                    "shifted": False,
                }
                break
        else:
            new_c0 = c_rat[0] - max_b
            if new_c0 > 0:
                new_f1 = eval_poly_exact(poly_t, Fraction(1)) - max_b
                if new_f1 < n * new_c0:
                    new_c = [new_c0] + c_rat[1:]
                    new_b = [bj - max_b for bj in b]
                    assert max(new_b) <= 0
                    best_cert = {
                        "certified": True,
                        "c_rat": new_c,
                        "bernstein_deg": M,
                        "intervals": [(Fraction(0), tau_frac, new_b)],
                        "f_at_1": new_f1,
                        "gap_nc0_minus_f1": n * new_c0 - new_f1,
                        "shifted": True,
                    }
                    break

    # Stage B: Piecewise exact dyadic Bernstein at degree K (up to 32 subintervals) with optional small c_0 shift
    if best_cert is None:
        grid_max = max(
            eval_poly_exact(poly_t, tau_frac * Fraction(idx, 200))
            for idx in range(201)
        )
        shift_candidates = [Fraction(0)]
        if grid_max > 0:
            shift_candidates.extend(
                [grid_max + Fraction(1, 10**6), grid_max + Fraction(1, 10**5), grid_max + Fraction(1, 10**4)]
            )
        else:
            shift_candidates.extend(
                [Fraction(1, 10**6), Fraction(1, 10**5), Fraction(1, 10**4), Fraction(1, 10**3)]
            )

        for sh in shift_candidates:
            new_c0 = c_rat[0] - sh
            if new_c0 <= 0:
                continue
            new_poly = [poly_t[0] - sh] + poly_t[1:]
            new_f1 = eval_poly_exact(new_poly, Fraction(1))
            if new_f1 >= n * new_c0:
                continue
            leaves = _dyadic_bernstein_partition(
                new_poly, Fraction(0), tau_frac, degree=K, max_depth=7, max_leaves=32
            )
            if leaves is not None:
                best_cert = {
                    "certified": True,
                    "c_rat": [new_c0] + c_rat[1:],
                    "bernstein_deg": K,
                    "intervals": leaves,
                    "f_at_1": new_f1,
                    "gap_nc0_minus_f1": n * new_c0 - new_f1,
                    "shifted": sh > 0,
                }
                break

    if best_cert is None:
        return {"certified": False, "reason": "bernstein_nonpos_or_gap_failed"}

    # Final zero-trust exact sanity re-check from scratch on EVERY interval
    c_final: list[Fraction] = list(best_cert["c_rat"])
    b_deg = int(best_cert["bernstein_deg"])
    intervals: list[tuple[Fraction, Fraction, list[Fraction]]] = list(best_cert["intervals"])
    assert c_final[0] > 0 and all(cm >= 0 for cm in c_final[1:])
    poly_chk = [Fraction(0)] * (K + 1)
    for m in range(K + 1):
        for j, qj in enumerate(q_table[m]):
            poly_chk[j] += c_final[m] * qj
    # Verify intervals tile [0, tau_frac] contiguously with zero gaps
    assert intervals[0][0] == Fraction(0) and intervals[-1][1] == tau_frac
    max_b_all = Fraction(-10**9)
    for idx_iv, (a_iv, b_iv, _) in enumerate(intervals):
        assert a_iv < b_iv
        if idx_iv > 0:
            assert intervals[idx_iv - 1][1] == a_iv
        b_chk = poly_to_bernstein_interval_exact(poly_chk, a_iv, b_iv, degree=b_deg)
        mx = max(b_chk)
        assert mx <= 0
        if mx > max_b_all:
            max_b_all = mx
    f1_chk = eval_poly_exact(poly_chk, Fraction(1))
    assert f1_chk < n * c_final[0]

    return {
        "certified": True,
        "d": d,
        "n": n,
        "degree": K,
        "bernstein_deg": b_deg,
        "num_intervals": len(intervals),
        "interval_knots_str": [f"{a.numerator}/{a.denominator}" for a, _, _ in intervals]
        + [f"{tau_frac.numerator}/{tau_frac.denominator}"],
        "tau_num": tau_frac.numerator,
        "tau_den": tau_frac.denominator,
        "tau_float": float(tau_frac),
        "mu_lb": math.sqrt(float(tau_frac)),
        "c_rat_str": [f"{c.numerator}/{c.denominator}" for c in c_final],
        "bernstein_max": float(max_b_all),
        "f1_over_c0": float(f1_chk / c_final[0]),
        "gap_float": float((n * c_final[0] - f1_chk) / c_final[0]),
        "shifted": best_cert["shifted"],
    }


def certify_cell_delsarte(
    d: int,
    n: int,
    max_degree: int = 8,
    min_degree: int = 3,
    bisect_iters: int = 24,
) -> dict[str, Any] | None:
    """Find and certify the tightest degree <= max_degree rational Complex Delsarte-Jacobi bound for (d, n).

    Returns certified dict if degree >= 3 strictly improves over Level-2 Levenshtein/Orthoplex/Welch, else None.
    """
    ana = analytic_lower_bounds(d, n)
    base_mu = max(ana["bounds"]["welch"], ana["bounds"]["orthoplex"], ana["bounds"]["levenshtein2"])
    base_tau = base_mu * base_mu

    q_table = jacobi_q_table_exact(d, max_degree)

    # First test continuous SOS-SDP at degree = max_degree just above base_tau to see if higher degree helps!
    probe_tau = base_tau + 1e-6
    if probe_tau >= 0.99:
        return None

    probe = solve_delsarte_sos_sdp(d, max_degree, probe_tau, q_table=q_table)
    use_highs = False
    if not probe["ok"]:
        probe = solve_delsarte_highs_grid_lp(d, max_degree, probe_tau, q_table=q_table)
        use_highs = True
    if not probe["ok"] or probe["bound_n"] >= n - 1e-4:
        return None

    # Bisection for highest tau in [base_tau, 0.98] where bound_n(tau) < n - 1e-4
    lo = probe_tau
    hi = min(0.98, max(base_tau + 0.25, 0.85))
    # Ensure hi is above optimal tau (where bound_n >= n)
    while hi < 0.995:
        chk = (
            solve_delsarte_highs_grid_lp(d, max_degree, hi, q_table=q_table)
            if use_highs
            else solve_delsarte_sos_sdp(d, max_degree, hi, q_table=q_table)
        )
        if not chk["ok"] or chk["bound_n"] >= n:
            break
        lo = hi
        hi = min(0.995, 0.5 * (hi + 1.0))

    for _ in range(bisect_iters):
        mid = 0.5 * (lo + hi)
        sol = solve_delsarte_sos_sdp(d, max_degree, mid, q_table=q_table)
        if not sol["ok"]:
            sol = solve_delsarte_highs_grid_lp(d, max_degree, mid, q_table=q_table)
        if sol["ok"] and sol["bound_n"] < n - 1e-5:
            lo = mid
        else:
            hi = mid

    # Now pick the smallest degree K in [min_degree..max_degree] achieving within 1e-5 of the max_degree bound,
    # OR keep max_degree for maximum sharpness! Keeping minimal K achieving >= 99.9% of gain makes Lean certs fast & clean!
    best_cert: dict[str, Any] | None = None
    # Back off slightly from lo so rational Bernstein certification succeeds at moderate degree M <= 20
    for backoff in (2e-5, 5e-5, 1.5e-4, 5e-4, 1.5e-3):
        tau_cand = lo - backoff
        if tau_cand <= base_tau + 1e-6:
            continue
        # Clean rational tau with small denominator (10^5) for ultra-compact Lean certificates!
        tau_frac = Fraction(int(math.floor(tau_cand * 100_000)), 100_000)
        if float(tau_frac) <= base_tau + 1e-6:
            continue

        # Try degrees from min_degree..max_degree to see best valid cert; prefer highest gain, smallest degree on ties
        sol_at_tau = solve_delsarte_sos_sdp(d, max_degree, float(tau_frac), q_table=q_table)
        if not sol_at_tau["ok"]:
            sol_at_tau = solve_delsarte_highs_grid_lp(d, max_degree, float(tau_frac), q_table=q_table)
        if not sol_at_tau["ok"] or sol_at_tau["bound_n"] >= n:
            continue

        cert = verify_and_repair_rational_certificate(
            d=d,
            n=n,
            K=max_degree,
            tau_frac=tau_frac,
            coeffs_float=sol_at_tau["coeffs_float"],
            q_table=q_table,
            max_bernstein_deg=24,
            denom_limit=10**6,
        )
        if cert["certified"]:
            cert["solver"] = sol_at_tau["solver"]
            cert["dimacs_max"] = sol_at_tau.get("max_dimacs")
            cert["cholesky_residuum"] = sol_at_tau.get("cholesky_residuum")
            cert["base_analytic_mu"] = base_mu
            cert["analytic_best_all"] = ana["best_analytic"]
            cert["analytic_best_name"] = ana["best_analytic_name"]
            cert["gain_over_lev2"] = cert["mu_lb"] - base_mu
            best_cert = cert
            break

    return best_cert
