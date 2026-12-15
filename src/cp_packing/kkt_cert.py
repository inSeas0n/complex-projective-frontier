"""Stage 3 certification stack: Farkas KKT-lock (HiGHS SLP + gauge-fixed Newton),
perturbation-gated 200-digit mpmath/Arb PSLQ, 100-dps Arb coherence certs,
and exact 9-decimal 1-ULP BigInt P61 quantization & polish.
"""

from __future__ import annotations

import importlib
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Any

import flint
import mpmath as mp
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack, vstack
from scipy.sparse import eye as sp_eye
from scipy.sparse.linalg import lsqr

from cp_packing.core import (
    gram_matrix,
    max_coherence_sq,
    normalize_cols,
    verify_p61,
)

clarabel: Any = importlib.import_module("clarabel")


@dataclass
class KKTResult:
    z: np.ndarray
    mu: float
    mu_sq: float
    kkt_res: float
    comp_slack: float
    active_pairs: list[tuple[int, int]]
    lambdas: dict[tuple[int, int], float]
    locked: bool
    slp_iters: int


def _tangent_bases(z: np.ndarray) -> list[np.ndarray]:
    """For each unit column z_i in C^d, return a (d, d-1) matrix whose columns form a C-orthonormal
    basis of z_i^perp (2(d-1) real horizontal tangent directions automatically orthogonal to z_i and i*z_i).
    """
    d, n = z.shape
    bases: list[np.ndarray] = []
    for i in range(n):
        zi = z[:, i : i + 1]
        q_full, _ = np.linalg.qr(zi, mode="complete")
        # Ensure first column aligns with z_i; remaining d-1 columns span z_i^perp
        bases.append(q_full[:, 1:])
    return bases


def pair_horizontal_gradients(z: np.ndarray) -> tuple[np.ndarray, np.ndarray, list[tuple[int, int]]]:
    """Compute exact Gram matrix G = Z^* Z, squared magnitudes M2, and upper-tri pair list."""
    g = gram_matrix(z)
    m2 = g.real * g.real + g.imag * g.imag
    n = z.shape[1]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    return g, m2, pairs


def evaluate_farkas_kkt(
    z_in: np.ndarray,
    active_tol: float = 1e-6,
    comp_weight: float = 1e4,
) -> KKTResult:
    """Solve the normalized Hermitian Farkas KKT dual LP on CP^{d-1} via HiGHS.

    Finds symmetric lambda_{ij} >= 0, sum_{i<j} lambda_{ij} = 1 minimizing stationarity residual
    max_i ||sum_{j != i} lambda_{ij} nabla^{CP}_{z_i} |c_{ij}|^2||_inf + comp_weight * comp_slack,
    then reports exact Euclidean kkt_res = max_i ||g_i||_2 and comp_slack = sum lambda_e (mu^2 - |c_e|^2).
    """
    z = normalize_cols(z_in)
    d, n = z.shape
    g, m2, all_pairs = pair_horizontal_gradients(z)
    mu_sq = max(float(m2[i, j]) for i, j in all_pairs)
    mu = float(np.sqrt(max(mu_sq, 0.0)))

    # Select candidate active pairs within active_tol (with progressive widening if too few)
    cand_pairs = [(i, j) for i, j in all_pairs if mu_sq - float(m2[i, j]) <= active_tol]
    if len(cand_pairs) < d:
        cand_pairs = [(i, j) for i, j in all_pairs if mu_sq - float(m2[i, j]) <= max(active_tol * 100.0, 1e-3)]
    if not cand_pairs:
        cand_pairs = list(all_pairs)

    m_act = len(cand_pairs)
    # Sparse real stationarity matrix A_stat of shape (2*d*n, m_act)
    n_rows = 2 * d * n
    gaps = np.zeros(m_act, dtype=np.float64)
    rows_st: list[int] = []
    cols_st: list[int] = []
    vals_st: list[float] = []

    for e_idx, (i, j) in enumerate(cand_pairs):
        cij = g[i, j]
        m2ij = float(m2[i, j])
        gaps[e_idx] = max(0.0, mu_sq - m2ij)
        gi = 2.0 * (np.conj(cij) * z[:, j] - m2ij * z[:, i])
        gj = 2.0 * (cij * z[:, i] - m2ij * z[:, j])
        off_i = 2 * d * i
        off_j = 2 * d * j
        for r in range(d):
            for row_idx, val in (
                (off_i + r, float(gi.real[r])),
                (off_i + d + r, float(gi.imag[r])),
                (off_j + r, float(gj.real[r])),
                (off_j + d + r, float(gj.imag[r])),
            ):
                if val != 0.0:
                    rows_st.append(row_idx)
                    cols_st.append(e_idx)
                    vals_st.append(val)

    a_stat_sp = csc_matrix((vals_st, (rows_st, cols_st)), shape=(n_rows, m_act))

    # Solve exact Euclidean-norm Farkas SOCP via Clarabel (zero simplex cycling on degenerate faces!):
    #   vars x = [lam (m_act), t (1)]
    #   min t + comp_weight * gaps^T lam
    #   s.t. sum(lam) = 1, lam >= 0, (t, A_stat lam) in SOC(1 + n_rows)
    n_soc_vars = m_act + 1
    p_zero = csc_matrix((n_soc_vars, n_soc_vars), dtype=np.float64)
    q_obj = np.zeros(n_soc_vars, dtype=np.float64)
    q_obj[:m_act] = comp_weight * gaps
    q_obj[m_act] = 1.0

    # ZeroCone: sum(lam) = 1
    a_eq = csc_matrix((np.ones(m_act), (np.zeros(m_act, dtype=np.int64), np.arange(m_act))), shape=(1, n_soc_vars))
    # NonnegCone: -lam + s = 0 (s >= 0 -> lam >= 0)
    a_nn = hstack([-sp_eye(m_act, format="csc"), csc_matrix((m_act, 1))], format="csc")
    # SecondOrderCone: [-t; -A_stat lam] + s = 0 (s in SOC -> ||A_stat lam||_2 <= t)
    a_soc_top = csc_matrix(([-1.0], ([0], [m_act])), shape=(1, n_soc_vars))
    a_soc_bot = hstack([-a_stat_sp, csc_matrix((n_rows, 1))], format="csc")
    a_all = vstack([a_eq, a_nn, a_soc_top, a_soc_bot], format="csc")
    b_all = np.zeros(1 + m_act + 1 + n_rows, dtype=np.float64)
    b_all[0] = 1.0

    cones = [
        clarabel.ZeroConeT(1),
        clarabel.NonnegativeConeT(m_act),
        clarabel.SecondOrderConeT(1 + n_rows),
    ]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-14
    settings.tol_gap_rel = 1e-14
    settings.tol_feas = 1e-13
    settings.max_iter = 200
    solver = clarabel.DefaultSolver(p_zero, q_obj, a_all, b_all, cones, settings)
    sol = solver.solve()
    sol_x = getattr(sol, "x", None)
    if sol_x is None or len(sol_x) < m_act or not np.all(np.isfinite(sol_x[:m_act])):
        return KKTResult(
            z=z,
            mu=mu,
            mu_sq=mu_sq,
            kkt_res=float("inf"),
            comp_slack=float("inf"),
            active_pairs=cand_pairs,
            lambdas={},
            locked=False,
            slp_iters=0,
        )

    lam_vec = np.maximum(np.asarray(sol_x[:m_act], dtype=np.float64), 0.0)
    lam_sum = float(np.sum(lam_vec))
    if lam_sum > 0.0:
        lam_vec /= lam_sum

    # Recompute exact Euclidean stationarity residual & complementary slackness
    stat_vec = np.asarray(a_stat_sp @ lam_vec, dtype=np.float64)
    kkt_res = 0.0
    for i in range(n):
        off_i = 2 * d * i
        gi_re = stat_vec[off_i : off_i + d]
        gi_im = stat_vec[off_i + d : off_i + 2 * d]
        norm_i = float(np.sqrt(np.sum(gi_re * gi_re + gi_im * gi_im)))
        if norm_i > kkt_res:
            kkt_res = norm_i
    comp_slack = float(np.dot(lam_vec, gaps))

    lam_dict = {
        cand_pairs[e]: float(lam_vec[e])
        for e in range(m_act)
        if float(lam_vec[e]) > 1e-13
    }
    act_pairs = [cand_pairs[e] for e in range(m_act) if float(lam_vec[e]) > 1e-11]
    locked = (kkt_res <= 1e-10) and (comp_slack <= 1e-12)
    return KKTResult(
        z=z,
        mu=mu,
        mu_sq=mu_sq,
        kkt_res=kkt_res,
        comp_slack=comp_slack,
        active_pairs=act_pairs,
        lambdas=lam_dict,
        locked=locked,
        slp_iters=0,
    )


def _fp64_gauss_newton_kkt_polish(
    z_in: np.ndarray,
    kkt_seed: KKTResult,
    max_iters: int = 25,
) -> KKTResult:
    """Fast FP64 gauge-fixed active-set damped Gauss-Newton / Levenberg-Marquardt KKT polish.

    Bridges the quadratic SLP machine-precision floor (~1e-7 gradient residual at ~1e-15 mu^2)
    down to kkt_res <= 1e-13 and comp_slack <= 1e-15 in a few milliseconds.
    """
    z_fixed, order = canonical_gauge_fix(z_in)
    d, n = z_fixed.shape
    inv_order = {old: new for new, old in enumerate(order)}
    act_pairs = sorted(
        (min(inv_order[i], inv_order[j]), max(inv_order[i], inv_order[j]))
        for (i, j) in kkt_seed.active_pairs
    )
    if not act_pairs:
        return kkt_seed
    lam_map = {
        (min(inv_order[i], inv_order[j]), max(inv_order[i], inv_order[j])): val
        for (i, j), val in kkt_seed.lambdas.items()
    }

    free_vars, _ = _gauge_free_index_map(z_fixed)
    n_z = len(free_vars)
    m_act = len(act_pairs)
    n_tot = n_z + m_act + 1
    var_idx: dict[tuple[int, int, int], int] = {k: idx for idx, k in enumerate(free_vars)}

    x = np.zeros(n_tot, dtype=np.float64)
    for idx, (r, c, part) in enumerate(free_vars):
        x[idx] = float(z_fixed[r, c].real if part == 0 else z_fixed[r, c].imag)
    for e, pair in enumerate(act_pairs):
        x[n_z + e] = float(lam_map.get(pair, 1.0 / m_act))
    x[n_z + m_act] = float(kkt_seed.mu_sq)

    n_eqs = n + m_act + 2 * d * n + 1

    def unpack(xv: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
        zr = np.zeros((d, n), dtype=np.float64)
        zi = np.zeros((d, n), dtype=np.float64)
        for idx, (r, c, part) in enumerate(free_vars):
            if part == 0:
                zr[r, c] = xv[idx]
            else:
                zi[r, c] = xv[idx]
        return zr, zi, xv[n_z : n_z + m_act], float(xv[n_z + m_act])

    def eval_res_jac(xv: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        zr, zi, lams, msq = unpack(xv)
        f = np.zeros(n_eqs, dtype=np.float64)
        jmat = np.zeros((n_eqs, n_tot), dtype=np.float64)
        row = 0

        for j in range(n):
            f[row] = float(np.sum(zr[:, j] ** 2 + zi[:, j] ** 2) - 1.0)
            for r in range(d):
                if (r, j, 0) in var_idx:
                    jmat[row, var_idx[(r, j, 0)]] = 2.0 * zr[r, j]
                if (r, j, 1) in var_idx:
                    jmat[row, var_idx[(r, j, 1)]] = 2.0 * zi[r, j]
            row += 1

        cr_arr = np.zeros(m_act, dtype=np.float64)
        ci_arr = np.zeros(m_act, dtype=np.float64)
        m2_arr = np.zeros(m_act, dtype=np.float64)
        for e, (i, j) in enumerate(act_pairs):
            cr = float(np.dot(zr[:, i], zr[:, j]) + np.dot(zi[:, i], zi[:, j]))
            ci = float(np.dot(zr[:, i], zi[:, j]) - np.dot(zi[:, i], zr[:, j]))
            m2e = cr * cr + ci * ci
            cr_arr[e], ci_arr[e], m2_arr[e] = cr, ci, m2e
            f[row] = m2e - msq
            jmat[row, n_z + m_act] = -1.0
            for r in range(d):
                ai, bi, aj, bj = zr[r, i], zi[r, i], zr[r, j], zi[r, j]
                if (r, i, 0) in var_idx:
                    jmat[row, var_idx[(r, i, 0)]] += 2.0 * (cr * aj + ci * bj)
                if (r, i, 1) in var_idx:
                    jmat[row, var_idx[(r, i, 1)]] += 2.0 * (cr * bj - ci * aj)
                if (r, j, 0) in var_idx:
                    jmat[row, var_idx[(r, j, 0)]] += 2.0 * (cr * ai - ci * bi)
                if (r, j, 1) in var_idx:
                    jmat[row, var_idx[(r, j, 1)]] += 2.0 * (cr * bi + ci * ai)
            row += 1

        stat_base = row
        for e, (i, j) in enumerate(act_pairs):
            lam = float(lams[e])
            cr, ci, m2e = float(cr_arr[e]), float(ci_arr[e]), float(m2_arr[e])
            ti_re = 2.0 * (cr * zr[:, j] + ci * zi[:, j] - m2e * zr[:, i])
            ti_im = 2.0 * (cr * zi[:, j] - ci * zr[:, j] - m2e * zi[:, i])
            tj_re = 2.0 * (cr * zr[:, i] - ci * zi[:, i] - m2e * zr[:, j])
            tj_im = 2.0 * (cr * zi[:, i] + ci * zr[:, i] - m2e * zi[:, j])

            ri0 = stat_base + 2 * d * i
            rj0 = stat_base + 2 * d * j
            f[ri0 : ri0 + d] += lam * ti_re
            f[ri0 + d : ri0 + 2 * d] += lam * ti_im
            f[rj0 : rj0 + d] += lam * tj_re
            f[rj0 + d : rj0 + 2 * d] += lam * tj_im
            jmat[ri0 : ri0 + d, n_z + e] += ti_re
            jmat[ri0 + d : ri0 + 2 * d, n_z + e] += ti_im
            jmat[rj0 : rj0 + d, n_z + e] += tj_re
            jmat[rj0 + d : rj0 + 2 * d, n_z + e] += tj_im

            for r in range(d):
                if (r, i, 0) in var_idx:
                    c_idx = var_idx[(r, i, 0)]
                    jmat[ri0 + r, c_idx] += lam * (-2.0 * m2e)
                    jmat[rj0 + r, c_idx] += lam * (2.0 * cr)
                    jmat[rj0 + d + r, c_idx] += lam * (2.0 * ci)
                if (r, i, 1) in var_idx:
                    c_idx = var_idx[(r, i, 1)]
                    jmat[ri0 + d + r, c_idx] += lam * (-2.0 * m2e)
                    jmat[rj0 + r, c_idx] += lam * (-2.0 * ci)
                    jmat[rj0 + d + r, c_idx] += lam * (2.0 * cr)
                if (r, j, 0) in var_idx:
                    c_idx = var_idx[(r, j, 0)]
                    jmat[ri0 + r, c_idx] += lam * (2.0 * cr)
                    jmat[ri0 + d + r, c_idx] += lam * (-2.0 * ci)
                    jmat[rj0 + r, c_idx] += lam * (-2.0 * m2e)
                if (r, j, 1) in var_idx:
                    c_idx = var_idx[(r, j, 1)]
                    jmat[ri0 + r, c_idx] += lam * (2.0 * ci)
                    jmat[ri0 + d + r, c_idx] += lam * (2.0 * cr)
                    jmat[rj0 + d + r, c_idx] += lam * (-2.0 * m2e)

            for s in range(d):
                d_list = (
                    ((s, i, 0), zr[s, j], zi[s, j]),
                    ((s, i, 1), zi[s, j], -zr[s, j]),
                    ((s, j, 0), zr[s, i], -zi[s, i]),
                    ((s, j, 1), zi[s, i], zr[s, i]),
                )
                for key, dcr, dci in d_list:
                    if key not in var_idx:
                        continue
                    col_idx = var_idx[key]
                    dm2 = 2.0 * (cr * dcr + ci * dci)
                    jmat[ri0 : ri0 + d, col_idx] += 2.0 * lam * (dcr * zr[:, j] + dci * zi[:, j] - dm2 * zr[:, i])
                    jmat[ri0 + d : ri0 + 2 * d, col_idx] += 2.0 * lam * (
                        dcr * zi[:, j] - dci * zr[:, j] - dm2 * zi[:, i]
                    )
                    jmat[rj0 : rj0 + d, col_idx] += 2.0 * lam * (dcr * zr[:, i] - dci * zi[:, i] - dm2 * zr[:, j])
                    jmat[rj0 + d : rj0 + 2 * d, col_idx] += 2.0 * lam * (
                        dcr * zi[:, i] + dci * zr[:, i] - dm2 * zi[:, j]
                    )

        row += 2 * d * n
        f[row] = float(np.sum(lams) - 1.0)
        jmat[row, n_z : n_z + m_act] = 1.0
        return f, jmat

    damp = 1e-12
    f_cur, j_cur = eval_res_jac(x)
    res_cur = float(np.max(np.abs(f_cur)))
    use_sparse = n_tot > 220
    max_gn = min(max_iters, 10 if use_sparse else max_iters)
    for _ in range(max_gn):
        if res_cur < 1e-14:
            break
        reg = max(damp, min(1e-6, res_cur * res_cur * 1e-3))
        if use_sparse:
            j_sp = csc_matrix(j_cur)
            ls_out = lsqr(j_sp, -f_cur, damp=float(np.sqrt(reg)), atol=1e-13, btol=1e-13, iter_lim=400)
            dx = np.asarray(ls_out[0], dtype=np.float64)
            if not np.all(np.isfinite(dx)):
                damp *= 100.0
                continue
        else:
            jtj = j_cur.T @ j_cur
            jtf = j_cur.T @ f_cur
            jtj[np.diag_indices(n_tot)] += reg
            try:
                dx = np.linalg.solve(jtj, -jtf)
            except np.linalg.LinAlgError:
                damp *= 100.0
                continue
        alpha = 1.0
        accepted = False
        for _ls in range(6):
            x_try = x + alpha * dx
            f_try, j_try = eval_res_jac(x_try)
            r_try = float(np.max(np.abs(f_try)))
            if r_try < res_cur:
                x, f_cur, j_cur, res_cur = x_try, f_try, j_try, r_try
                damp = max(1e-16, damp * 0.2)
                accepted = True
                break
            alpha *= 0.5
        if not accepted:
            damp *= 100.0
            if damp > 1.0:
                break

    zr_f, zi_f, lams_f, _ = unpack(x)
    if float(np.min(lams_f)) < -1e-9:
        return kkt_seed
    z_pol = normalize_cols(zr_f + 1j * zi_f)
    # Only accept polished iterate if coherence did not worsen and KKT improved
    if max_coherence_sq(z_pol) > kkt_seed.mu_sq + 1e-10:
        return kkt_seed
    cand = evaluate_farkas_kkt(z_pol, active_tol=1e-11)
    if not cand.locked:
        cand2 = evaluate_farkas_kkt(z_pol, active_tol=1e-9)
        if cand2.kkt_res + 1e3 * cand2.comp_slack < cand.kkt_res + 1e3 * cand.comp_slack:
            cand = cand2
    cand.slp_iters = kkt_seed.slp_iters
    if cand.kkt_res + 1e3 * cand.comp_slack < kkt_seed.kkt_res + 1e3 * kkt_seed.comp_slack:
        return cand
    return kkt_seed


def farkas_kkt_lock(
    z_init: np.ndarray,
    max_slp_iters: int = 120,
    init_radius: float = 0.05,
    min_radius: float = 1e-15,
    kkt_tol: float = 1e-10,
    slack_tol: float = 1e-12,
) -> KKTResult:
    """Lock a CP^{d-1} packing to a pre-quantization Farkas KKT stationary point via trust-region
    HiGHS minimax SLP in horizontal tangent coordinates.

    Converges quadratically on the active minimax face and achieves kkt_res <= 1e-10, comp_slack <= 1e-12.
    """
    z = normalize_cols(z_init)
    d, n = z.shape
    dim_tan = 2 * (d - 1)
    n_vars = n * dim_tan  # real horizontal tangent variables + 1 epigraph variable t

    radius = init_radius
    cur_mu_sq = max_coherence_sq(z)
    iters_done = 0

    for it in range(1, max_slp_iters + 1):
        iters_done = it
        g, m2, all_pairs = pair_horizontal_gradients(z)
        cur_mu_sq = max(float(m2[i, j]) for i, j in all_pairs)

        # Include all pairs within a generous active window (or all pairs when m <= 400)
        if len(all_pairs) <= 450:
            sel_pairs = all_pairs
        else:
            win = max(20.0 * radius, 0.05)
            sel_pairs = [(i, j) for i, j in all_pairs if cur_mu_sq - float(m2[i, j]) <= win]
            if len(sel_pairs) < 4 * n:
                order = np.argsort([cur_mu_sq - float(m2[i, j]) for i, j in all_pairs])
                sel_pairs = [all_pairs[int(k)] for k in order[: min(len(all_pairs), 6 * n)]]

        bases = _tangent_bases(z)
        m_sel = len(sel_pairs)

        # Build sparse LP: min t s.t. m2_ij + J_ij @ delta - t <= 0, -radius <= delta <= radius
        rows_slp: list[int] = []
        cols_slp: list[int] = []
        vals_slp: list[float] = []
        b_ub = np.zeros(m_sel, dtype=np.float64)
        dm1 = d - 1
        for row, (i, j) in enumerate(sel_pairs):
            cij = g[i, j]
            m2ij = float(m2[i, j])
            b_ub[row] = -m2ij
            rows_slp.append(row)
            cols_slp.append(n_vars)
            vals_slp.append(-1.0)

            proj_i = bases[i].conj().T @ (2.0 * np.conj(cij) * z[:, j])
            proj_j = bases[j].conj().T @ (2.0 * cij * z[:, i])
            off_i = i * dim_tan
            off_j = j * dim_tan
            for k in range(dm1):
                rows_slp.extend((row, row, row, row))
                cols_slp.extend((off_i + k, off_i + dm1 + k, off_j + k, off_j + dm1 + k))
                vals_slp.extend(
                    (float(proj_i.real[k]), float(proj_i.imag[k]), float(proj_j.real[k]), float(proj_j.imag[k]))
                )

        a_ub_slp = csc_matrix((vals_slp, (rows_slp, cols_slp)), shape=(m_sel, n_vars + 1))
        c_obj = np.zeros(n_vars + 1, dtype=np.float64)
        c_obj[n_vars] = 1.0
        bounds = [(-radius, radius)] * n_vars + [(None, cur_mu_sq)]

        res = linprog(
            c_obj,
            A_ub=a_ub_slp,
            b_ub=b_ub,
            bounds=bounds,
            method="highs",
            options={"time_limit": 1.5},
        )
        if not res.success or res.x is None:
            radius *= 0.25
            if radius < min_radius:
                break
            continue

        delta = res.x[:n_vars]
        t_pred = float(res.x[n_vars])
        pred_dec = cur_mu_sq - t_pred

        # Retract step onto CP^{d-1} with backtracking if needed
        step_norm = float(np.max(np.abs(delta)))
        if step_norm < 1e-16 or pred_dec <= 1e-17:
            kkt_now = evaluate_farkas_kkt(z, active_tol=max(1e-8, 10.0 * radius))
            if kkt_now.kkt_res <= kkt_tol and kkt_now.comp_slack <= slack_tol:
                kkt_now.slp_iters = iters_done
                return kkt_now
            radius *= 0.25
            if radius < min_radius:
                break
            continue

        # Form complex tangent step V
        v_step = np.zeros_like(z)
        for i in range(n):
            off_i = i * dim_tan
            u_re = delta[off_i : off_i + (d - 1)]
            u_im = delta[off_i + (d - 1) : off_i + dim_tan]
            v_step[:, i] = bases[i] @ (u_re + 1j * u_im)

        z_try = normalize_cols(z + v_step)
        new_mu_sq = max_coherence_sq(z_try)
        act_dec = cur_mu_sq - new_mu_sq

        if act_dec > 0.0:
            z = z_try
            ratio = act_dec / max(pred_dec, 1e-30)
            if ratio > 0.75 and step_norm >= 0.9 * radius:
                radius = min(0.2, radius * 1.6)
            elif ratio < 0.25:
                radius = max(min_radius, radius * 0.5)
            cur_mu_sq = new_mu_sq
        else:
            radius *= 0.35
            if radius < min_radius:
                break

        # Periodic KKT check
        if it % 6 == 0 or radius < 1e-11:
            kkt_now = evaluate_farkas_kkt(z, active_tol=1e-9)
            if kkt_now.kkt_res <= kkt_tol and kkt_now.comp_slack <= slack_tol:
                kkt_now.slp_iters = iters_done
                return kkt_now

    # Final KKT evaluation + FP64 gauge-fixed active-set Gauss-Newton polish
    best_kkt: KKTResult | None = None
    for tol in (1e-12, 1e-10, 1e-8, 1e-6):
        cand = evaluate_farkas_kkt(z, active_tol=tol)
        cand.slp_iters = iters_done
        if cand.locked:
            return cand
        if best_kkt is None or (cand.kkt_res + 1e3 * cand.comp_slack) < (
            best_kkt.kkt_res + 1e3 * best_kkt.comp_slack
        ):
            best_kkt = cand
    assert best_kkt is not None
    if not best_kkt.locked and best_kkt.kkt_res < 1e-3:
        best_kkt = _fp64_gauss_newton_kkt_polish(best_kkt.z, best_kkt, max_iters=25)
    return best_kkt


def canonical_gauge_fix(z_in: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Remove U(d) x U(1)^n continuous symmetries via pivoted QR + positive-real phase anchoring.

    Returns (Z_fixed, pivot_order) where the first d columns of Z_fixed are upper triangular
    with positive real diagonals, and every remaining column has its first significant entry > 0 real.
    """
    z = normalize_cols(z_in)
    d, n = z.shape
    # Pivoted QR chooses maximally well-conditioned basis columns first
    _, _, piv = qr(z, mode="economic", pivoting=True)
    order = [int(k) for k in piv]
    z_ord = z[:, order]

    # QR on first d columns -> U^* Z_d is upper triangular
    q_mat, _ = np.linalg.qr(z_ord[:, :d], mode="complete")
    z_rot = q_mat.conj().T @ z_ord

    # Fix U(1) phase on each column: first d columns have real positive diagonal;
    # columns j >= d have first entry with |entry| > 1e-4 rotated to positive real.
    for j in range(n):
        if j < d:
            anchor = z_rot[j, j]
        else:
            anchor = 0.0 + 0.0j
            for r in range(d):
                if abs(z_rot[r, j]) > 1e-4:
                    anchor = z_rot[r, j]
                    break
            if abs(anchor) <= 1e-4:
                r_max = int(np.argmax(np.abs(z_rot[:, j])))
                anchor = z_rot[r_max, j]
        if abs(anchor) > 1e-15:
            z_rot[:, j] *= np.conj(anchor) / abs(anchor)
        # Clean numerical noise below strict upper triangle on first d columns
        if j < d:
            z_rot[j + 1 :, j] = 0.0
            z_rot[j, j] = complex(abs(z_rot[j, j].real), 0.0)
    return normalize_cols(z_rot), order


def _gauge_free_index_map(z_fixed: np.ndarray) -> tuple[list[tuple[int, int, int]], list[tuple[int, int, str]]]:
    """Identify the free real coordinates of a gauge-fixed (d, n) complex matrix.

    Returns:
      free_vars: list of (row, col, part) where part=0 (re) or 1 (im).
      fixed_zero: list of (row, col, kind) for exact-zero structural entries.
    """
    d, n = z_fixed.shape
    free_vars: list[tuple[int, int, int]] = []
    fixed_zero: list[tuple[int, int, str]] = []
    for j in range(n):
        if j < d:
            # Upper triangle: r < j free (re, im), r = j real positive (re free, im = 0), r > j = 0
            for r in range(j):
                free_vars.append((r, j, 0))
                free_vars.append((r, j, 1))
            free_vars.append((j, j, 0))
            fixed_zero.append((j, j, "im"))
            for r in range(j + 1, d):
                fixed_zero.append((r, j, "re"))
                fixed_zero.append((r, j, "im"))
        else:
            # Find phase-anchor row (first row with |z| > 1e-4 and |im| < 1e-10)
            anchor_r = -1
            for r in range(d):
                if abs(z_fixed[r, j]) > 1e-4 and abs(z_fixed[r, j].imag) < 1e-7:
                    anchor_r = r
                    break
            if anchor_r < 0:
                anchor_r = int(np.argmax(np.abs(z_fixed[:, j])))
            for r in range(d):
                free_vars.append((r, j, 0))
                if r == anchor_r:
                    fixed_zero.append((r, j, "im"))
                else:
                    free_vars.append((r, j, 1))
    return free_vars, fixed_zero


def _mp_gauss_newton_kkt(
    z_fixed: np.ndarray,
    active_pairs: list[tuple[int, int]],
    lambdas: dict[tuple[int, int], float],
    mu_sq_init: float,
    dps: int = 220,
    max_iters: int = 25,
) -> dict[str, Any]:
    """Lift a gauge-fixed KKT-locked packing to `dps`-digit mpmath Newton/Gauss-Newton KKT refinement."""
    d, n = z_fixed.shape
    free_vars, _ = _gauge_free_index_map(z_fixed)
    n_z = len(free_vars)
    m_act = len(active_pairs)
    n_tot = n_z + m_act + 1  # [z_free, lam_act, mu_sq]

    # Map (r, c, part) -> index in x
    var_idx: dict[tuple[int, int, int], int] = {k: idx for idx, k in enumerate(free_vars)}

    with mp.workdps(dps):
        x = mp.matrix(n_tot, 1)
        for idx, (r, c, part) in enumerate(free_vars):
            val = z_fixed[r, c].real if part == 0 else z_fixed[r, c].imag
            x[idx] = mp.mpf(repr(float(val)))
        for e, pair in enumerate(active_pairs):
            x[n_z + e] = mp.mpf(repr(float(lambdas.get(pair, 1.0 / max(1, m_act)))))
        x[n_z + m_act] = mp.mpf(repr(float(mu_sq_init)))

        # Equation list:
        #   n unit-norm equations: ||z_j||^2 - 1 = 0
        #   m_act active overlap equations: |z_i^* z_j|^2 - mu_sq = 0
        #   n_z projected stationarity equations (exact derivative of sum_e lam_e |c_e|^2 - sum_j nu_j (||z_j||^2-1)
        #     Actually using horizontal gradient directly along each free coordinate or full 2*d*n stationarity!)
        #   1 normalization equation: sum_e lam_e - 1 = 0
        n_eqs = n + m_act + 2 * d * n + 1

        def unpack(xv: Any) -> tuple[list[list[Any]], list[list[Any]], list[Any], Any]:
            z_re = [[mp.mpf(0) for _ in range(n)] for _ in range(d)]
            z_im = [[mp.mpf(0) for _ in range(n)] for _ in range(d)]
            for idx, (r, c, part) in enumerate(free_vars):
                if part == 0:
                    z_re[r][c] = xv[idx]
                else:
                    z_im[r][c] = xv[idx]
            lams = [xv[n_z + e] for e in range(m_act)]
            msq = xv[n_z + m_act]
            return z_re, z_im, lams, msq

        def eval_res_and_jac(xv: Any) -> tuple[Any, Any]:
            z_re, z_im, lams, msq = unpack(xv)
            f = mp.matrix(n_eqs, 1)
            jmat = mp.matrix(n_eqs, n_tot)
            row = 0

            # 1. Unit norms: sum_r (z_re[r][j]^2 + z_im[r][j]^2) - 1 = 0
            for j in range(n):
                s = mp.mpf(-1)
                for r in range(d):
                    a, b = z_re[r][j], z_im[r][j]
                    s += a * a + b * b
                    if (r, j, 0) in var_idx:
                        jmat[row, var_idx[(r, j, 0)]] = 2 * a
                    if (r, j, 1) in var_idx:
                        jmat[row, var_idx[(r, j, 1)]] = 2 * b
                f[row] = s
                row += 1

            # Precompute active inner products c_ij = z_i^* z_j = (cr, ci) and m2 = cr^2 + ci^2
            c_re_list: list[Any] = []
            c_im_list: list[Any] = []
            m2_list: list[Any] = []
            for e, (i, j) in enumerate(active_pairs):
                cr = mp.mpf(0)
                ci = mp.mpf(0)
                for r in range(d):
                    ai, bi = z_re[r][i], z_im[r][i]
                    aj, bj = z_re[r][j], z_im[r][j]
                    cr += ai * aj + bi * bj
                    ci += ai * bj - bi * aj
                m2e = cr * cr + ci * ci
                c_re_list.append(cr)
                c_im_list.append(ci)
                m2_list.append(m2e)

                # 2. Active overlap: m2e - msq = 0
                f[row] = m2e - msq
                jmat[row, n_z + m_act] = mp.mpf(-1)
                for r in range(d):
                    # d(m2e)/d(z_i) = 2*(conj(c_ij)*z_j)
                    # conj(c_ij)*z_j = (cr - i*ci)*(aj + i*bj) = (cr*aj + ci*bj) + i*(cr*bj - ci*aj)
                    aj, bj = z_re[r][j], z_im[r][j]
                    ai, bi = z_re[r][i], z_im[r][i]
                    if (r, i, 0) in var_idx:
                        jmat[row, var_idx[(r, i, 0)]] += 2 * (cr * aj + ci * bj)
                    if (r, i, 1) in var_idx:
                        jmat[row, var_idx[(r, i, 1)]] += 2 * (cr * bj - ci * aj)
                    # d(m2e)/d(z_j) = 2*(c_ij*z_i) = 2*((cr*ai - ci*bi) + i*(cr*bi + ci*ai))
                    if (r, j, 0) in var_idx:
                        jmat[row, var_idx[(r, j, 0)]] += 2 * (cr * ai - ci * bi)
                    if (r, j, 1) in var_idx:
                        jmat[row, var_idx[(r, j, 1)]] += 2 * (cr * bi + ci * ai)
                row += 1

            # 3. Full 2*d*n horizontal stationarity equations:
            #    g_i = sum_{e=(i,j)} lam_e * 2*(conj(c_e)*z_j - m2_e*z_i)
            #        + sum_{e=(j,i)} lam_e * 2*(c_e*z_j - m2_e*z_i) = 0
            stat_base = row
            for e, (i, j) in enumerate(active_pairs):
                lam = lams[e]
                cr, ci, m2e = c_re_list[e], c_im_list[e], m2_list[e]
                for r in range(d):
                    ai, bi = z_re[r][i], z_im[r][i]
                    aj, bj = z_re[r][j], z_im[r][j]
                    # Term for i
                    ti_re = 2 * (cr * aj + ci * bj - m2e * ai)
                    ti_im = 2 * (cr * bj - ci * aj - m2e * bi)
                    ri_re = stat_base + 2 * d * i + r
                    ri_im = stat_base + 2 * d * i + d + r
                    f[ri_re] += lam * ti_re
                    f[ri_im] += lam * ti_im
                    jmat[ri_re, n_z + e] += ti_re
                    jmat[ri_im, n_z + e] += ti_im

                    # Term for j
                    tj_re = 2 * (cr * ai - ci * bi - m2e * aj)
                    tj_im = 2 * (cr * bi + ci * ai - m2e * bj)
                    rj_re = stat_base + 2 * d * j + r
                    rj_im = stat_base + 2 * d * j + d + r
                    f[rj_re] += lam * tj_re
                    f[rj_im] += lam * tj_im
                    jmat[rj_re, n_z + e] += tj_re
                    jmat[rj_im, n_z + e] += tj_im

                    # Direct derivatives wrt z_i[r], z_j[r] (excluding c_e, m2_e chain terms below)
                    if (r, i, 0) in var_idx:
                        c_idx = var_idx[(r, i, 0)]
                        jmat[ri_re, c_idx] += lam * (-2 * m2e)
                        jmat[rj_re, c_idx] += lam * (2 * cr)
                        jmat[rj_im, c_idx] += lam * (2 * ci)
                    if (r, i, 1) in var_idx:
                        c_idx = var_idx[(r, i, 1)]
                        jmat[ri_im, c_idx] += lam * (-2 * m2e)
                        jmat[rj_re, c_idx] += lam * (-2 * ci)
                        jmat[rj_im, c_idx] += lam * (2 * cr)
                    if (r, j, 0) in var_idx:
                        c_idx = var_idx[(r, j, 0)]
                        jmat[ri_re, c_idx] += lam * (2 * cr)
                        jmat[ri_im, c_idx] += lam * (-2 * ci)
                        jmat[rj_re, c_idx] += lam * (-2 * m2e)
                    if (r, j, 1) in var_idx:
                        c_idx = var_idx[(r, j, 1)]
                        jmat[ri_re, c_idx] += lam * (2 * ci)
                        jmat[ri_im, c_idx] += lam * (2 * cr)
                        jmat[rj_im, c_idx] += lam * (-2 * m2e)

                # Chain derivatives through cr, ci, m2e wrt every coordinate s of z_i and z_j
                for s in range(d):
                    ais, bis = z_re[s][i], z_im[s][i]
                    ajs, bjs = z_re[s][j], z_im[s][j]
                    # Derivatives of (cr, ci, m2e) wrt (ais, bis, ajs, bjs)
                    d_list: list[tuple[tuple[int, int, int], Any, Any]] = [
                        ((s, i, 0), ajs, bjs),
                        ((s, i, 1), bjs, -ajs),
                        ((s, j, 0), ais, -bis),
                        ((s, j, 1), bis, ais),
                    ]
                    for key, dcr, dci in d_list:
                        if key not in var_idx:
                            continue
                        col_idx = var_idx[key]
                        dm2 = 2 * (cr * dcr + ci * dci)
                        for r in range(d):
                            air, bir = z_re[r][i], z_im[r][i]
                            ajr, bjr = z_re[r][j], z_im[r][j]
                            ri_re = stat_base + 2 * d * i + r
                            ri_im = stat_base + 2 * d * i + d + r
                            rj_re = stat_base + 2 * d * j + r
                            rj_im = stat_base + 2 * d * j + d + r
                            jmat[ri_re, col_idx] += 2 * lam * (dcr * ajr + dci * bjr - dm2 * air)
                            jmat[ri_im, col_idx] += 2 * lam * (dcr * bjr - dci * ajr - dm2 * bir)
                            jmat[rj_re, col_idx] += 2 * lam * (dcr * air - dci * bir - dm2 * ajr)
                            jmat[rj_im, col_idx] += 2 * lam * (dcr * bir + dci * air - dm2 * bjr)

            row += 2 * d * n

            # 4. Normalization: sum_e lam_e - 1 = 0
            f[row] = sum(lams, mp.mpf(-1))
            for e in range(m_act):
                jmat[row, n_z + e] = mp.mpf(1)
            return f, jmat

        res_norm = mp.mpf("1e100")
        damp = mp.mpf("1e-20")
        for _it in range(max_iters):
            f_vec, j_mat = eval_res_and_jac(x)
            res_norm = mp.norm(f_vec, p=mp.inf)
            if res_norm < mp.mpf("1e-185"):
                break
            jt = j_mat.T
            jtj = jt * j_mat
            jtf = jt * f_vec
            # Adaptive Levenberg-Marquardt damping scaled to residual squared
            lam_lm = min(mp.mpf("1e-10"), max(damp, res_norm * res_norm * mp.mpf("1e-4")))
            for k in range(n_tot):
                jtj[k, k] += lam_lm
            try:
                dx = mp.lu_solve(jtj, -jtf)
            except ZeroDivisionError:
                damp *= mp.mpf("100")
                continue

            # Line search on residual norm
            alpha = mp.mpf(1)
            accepted = False
            for _ls in range(6):
                x_try = x + alpha * dx
                f_try, _ = eval_res_and_jac(x_try)
                n_try = mp.norm(f_try, p=mp.inf)
                if n_try < res_norm:
                    x = x_try
                    res_norm = n_try
                    damp = max(mp.mpf("1e-350"), damp * mp.mpf("0.1"))
                    accepted = True
                    break
                alpha *= mp.mpf("0.5")
            if not accepted:
                damp *= mp.mpf("100")
                if damp > mp.mpf("1"):
                    break

        z_re_f, z_im_f, lams_f, msq_f = unpack(x)
        # Check non-active pairs do not exceed msq_f
        max_inactive = mp.mpf(0)
        act_set = set(active_pairs)
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) in act_set:
                    continue
                cr = sum((z_re_f[r][i] * z_re_f[r][j] + z_im_f[r][i] * z_im_f[r][j] for r in range(d)), mp.mpf(0))
                ci = sum((z_re_f[r][i] * z_im_f[r][j] - z_im_f[r][i] * z_re_f[r][j] for r in range(d)), mp.mpf(0))
                m2_ij = cr * cr + ci * ci
                if m2_ij > max_inactive:
                    max_inactive = m2_ij

        return {
            "converged": bool(res_norm < mp.mpf("1e-180")) and bool(max_inactive <= msq_f + mp.mpf("1e-170")),
            "residual_str": mp.nstr(res_norm, 12),
            "residual_float": float(res_norm),
            "mu_sq_mp_str": mp.nstr(msq_f, 205),
            "mu_mp_str": mp.nstr(mp.sqrt(msq_f), 205),
            "min_lam_float": float(min(lams_f)) if lams_f else 0.0,
            "inactive_gap_float": float(msq_f - max_inactive),
            "z_re_str": [[mp.nstr(z_re_f[r][c], 40) for c in range(n)] for r in range(d)],
            "z_im_str": [[mp.nstr(z_im_f[r][c], 40) for c in range(n)] for r in range(d)],
        }


def _pslq_minimal_poly(
    val_str: str,
    max_degree: int = 8,
    max_coeff: int = 10**9,
    dps: int = 210,
    eval_tol: str = "1e-150",
) -> dict[str, Any] | None:
    """Run PSLQ on a 200-digit scalar to recover an exact primitive integer minimal polynomial."""
    with mp.workdps(dps):
        x = mp.mpf(val_str)
        tol = mp.mpf(eval_tol)
        for deg in range(1, max_degree + 1):
            powers = [x**k for k in range(deg + 1)]
            rel = mp.pslq(powers, tol=mp.mpf("1e-140"), maxcoeff=max_coeff, maxsteps=5000)
            if rel is None:
                continue
            coeffs = [int(c) for c in rel]
            if coeffs[-1] == 0:
                continue
            if coeffs[-1] < 0:
                coeffs = [-c for c in coeffs]
            g = 0
            for c in coeffs:
                g = gcd(g, abs(c))
            if g > 1:
                coeffs = [c // g for c in coeffs]
            if max(abs(c) for c in coeffs) > max_coeff:
                continue
            val_eval = sum((mp.mpf(coeffs[k]) * (x**k) for k in range(deg + 1)), mp.mpf(0))
            if abs(val_eval) < tol:
                # Rigorous Arb interval enclosure & IVT root bracket around x (+/- 1e-145)
                flint.ctx.dps = 190
                mid = flint.arb(val_str[:185])
                rad = flint.arb("1e-145")
                x_ball = flint.arb(mid, rad)
                p_ball = flint.arb(0)
                xp = flint.arb(1)
                for c in coeffs:
                    p_ball += flint.arb(c) * xp
                    xp *= x_ball
                # Also verify strict sign change at endpoints mid - rad and mid + rad (simple root IVT)
                def _eval_arb(pt: Any) -> Any:
                    acc = flint.arb(0)
                    pw = flint.arb(1)
                    for c_val in coeffs:
                        acc += flint.arb(c_val) * pw
                        pw *= pt
                    return acc

                p_lo = _eval_arb(mid - rad)
                p_hi = _eval_arb(mid + rad)
                ivt_bracketed = bool((p_lo * p_hi).upper() < 0)
                arb_contains_zero = bool(p_ball.contains(0)) and ivt_bracketed
                return {
                    "degree": deg,
                    "coeffs_asc": coeffs,
                    "eval_residual_str": mp.nstr(abs(val_eval), 10),
                    "arb_contains_zero": arb_contains_zero,
                    "ivt_bracketed": ivt_bracketed,
                }
    return None


def perturbation_gated_pslq(
    z_locked: np.ndarray,
    kkt_res_obj: KKTResult,
    rng: np.random.Generator,
    max_degree: int = 8,
    max_coeff: int = 10**9,
) -> dict[str, Any]:
    """Execute the mandatory inline Perturbation-Gated 200-Digit Arb/PSLQ Protocol (Section 3.2).

    Lifts base KKT solution to 200 digits, searches for a minimal polynomial of mu^2, and accepts
    iff TWO independent tangent perturbations (1e-4 and 1e-13) re-converge to 200 digits and yield
    the EXACT SAME primitive integer minimal polynomial with residual < 1e-150 and Arb enclosure.
    """
    z_fixed, order = canonical_gauge_fix(z_locked)
    inv_order = {old: new for new, old in enumerate(order)}
    act_fixed = sorted(
        (min(inv_order[i], inv_order[j]), max(inv_order[i], inv_order[j]))
        for (i, j) in kkt_res_obj.active_pairs
    )
    lam_fixed = {
        (min(inv_order[i], inv_order[j]), max(inv_order[i], inv_order[j])): val
        for (i, j), val in kkt_res_obj.lambdas.items()
    }

    base_hp = _mp_gauss_newton_kkt(z_fixed, act_fixed, lam_fixed, kkt_res_obj.mu_sq, dps=220)
    if not base_hp["converged"]:
        return {
            "status": "HP_KKT_NOT_CONVERGED",
            "base_residual": base_hp["residual_str"],
            "accepted": False,
        }

    base_poly = _pslq_minimal_poly(base_hp["mu_sq_mp_str"], max_degree=max_degree, max_coeff=max_coeff)
    if base_poly is None:
        return {
            "status": "NO_LOW_DEGREE_MINPOLY",
            "base_residual": base_hp["residual_str"],
            "mu_sq_50dps": base_hp["mu_sq_mp_str"][:55],
            "accepted": False,
        }

    # Perturbation-gate: 1e-4 and 1e-13 independent random tangent perturbations
    pert_reports: list[dict[str, Any]] = []
    all_match = True
    for eps in (1e-4, 1e-13):
        noise = rng.standard_normal(z_locked.shape) + 1j * rng.standard_normal(z_locked.shape)
        # Project noise horizontally
        ip = np.sum(np.conj(z_locked) * noise, axis=0, keepdims=True)
        tang = noise - z_locked * ip
        tang /= max(float(np.linalg.norm(tang)), 1e-15)
        z_pert = normalize_cols(z_locked + eps * tang)
        kkt_p = farkas_kkt_lock(z_pert, max_slp_iters=100, init_radius=max(0.02, 5.0 * eps))
        if not kkt_p.locked:
            all_match = False
            pert_reports.append({"eps": eps, "kkt_locked": False, "kkt_res": kkt_p.kkt_res})
            continue
        zp_fixed, p_ord = canonical_gauge_fix(kkt_p.z)
        p_inv = {old: new for new, old in enumerate(p_ord)}
        p_act = sorted(
            (min(p_inv[i], p_inv[j]), max(p_inv[i], p_inv[j])) for (i, j) in kkt_p.active_pairs
        )
        p_lam = {
            (min(p_inv[i], p_inv[j]), max(p_inv[i], p_inv[j])): val
            for (i, j), val in kkt_p.lambdas.items()
        }
        hp_p = _mp_gauss_newton_kkt(zp_fixed, p_act, p_lam, kkt_p.mu_sq, dps=220)
        if not hp_p["converged"]:
            all_match = False
            pert_reports.append({"eps": eps, "kkt_locked": True, "hp_converged": False, "res": hp_p["residual_str"]})
            continue
        poly_p = _pslq_minimal_poly(hp_p["mu_sq_mp_str"], max_degree=max_degree, max_coeff=max_coeff)
        matched = (poly_p is not None) and (poly_p["coeffs_asc"] == base_poly["coeffs_asc"]) and poly_p["arb_contains_zero"]
        if not matched:
            all_match = False
        pert_reports.append(
            {
                "eps": eps,
                "kkt_locked": True,
                "hp_converged": True,
                "hp_residual": hp_p["residual_str"],
                "matched_poly": matched,
                "coeffs_asc": poly_p["coeffs_asc"] if poly_p else None,
            }
        )

    accepted = all_match and bool(base_poly["arb_contains_zero"])
    return {
        "status": "PERTURBATION_VERIFIED_MINPOLY" if accepted else "PSLQ_REJECTED_BY_PERTURBATION_GATE",
        "accepted": accepted,
        "base_residual": base_hp["residual_str"],
        "mu_sq_60dps": base_hp["mu_sq_mp_str"][:65],
        "mu_60dps": base_hp["mu_mp_str"][:65],
        "minpoly_mu_sq": base_poly,
        "perturbation_checks": pert_reports,
    }


def certify_arb_coherence(z_in: np.ndarray, dps: int = 100) -> dict[str, Any]:
    """Compute a rigorous `dps`-digit flint.arb interval enclosure for coherence mu(Z) and mu(Z)^2."""
    d, n = z_in.shape
    flint.ctx.dps = dps + 20
    cols: list[list[Any]] = []
    norm2s: list[Any] = []
    for j in range(n):
        col = [flint.acb(flint.arb(repr(float(z_in[r, j].real))), flint.arb(repr(float(z_in[r, j].imag)))) for r in range(d)]
        n2 = flint.arb(0)
        for v in col:
            n2 += v.real * v.real + v.imag * v.imag
        cols.append(col)
        norm2s.append(n2)

    max_hi = flint.arb(0)
    max_lo = flint.arb(0)
    best_pair = (0, 1)
    best_interval = flint.arb(0)
    for i in range(n):
        for j in range(i + 1, n):
            dot = flint.acb(0, 0)
            for r in range(d):
                dot += cols[i][r].conjugate() * cols[j][r]
            ov2 = dot.real * dot.real + dot.imag * dot.imag
            ratio = ov2 / (norm2s[i] * norm2s[j])
            if ratio.upper() > max_hi:
                max_hi = ratio.upper()
                best_pair = (i, j)
                best_interval = ratio
            if ratio.lower() > max_lo:
                max_lo = ratio.lower()

    mu_iv = best_interval.sqrt()
    return {
        "dps": dps,
        "mu_sq_str": best_interval.str(dps),
        "mu_str": mu_iv.str(dps),
        "mu_upper_float": float(mu_iv.upper()),
        "mu_lower_float": float(mu_iv.lower()),
        "worst_pair": list(best_pair),
        "interval_radius": float(mu_iv.rad()),
    }


def _matrix_to_p61_ints(z_in: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Scale each column to max(|re|, |im|) = 1 and round to 10^9 integer grid."""
    z = normalize_cols(z_in)
    d, n = z.shape
    re_int = np.zeros((d, n), dtype=np.int64)
    im_int = np.zeros((d, n), dtype=np.int64)
    scale_grid = 10**9
    for j in range(n):
        m = max(float(np.max(np.abs(z[:, j].real))), float(np.max(np.abs(z[:, j].imag))))
        col = z[:, j] / max(m, 1e-30)
        re_int[:, j] = np.rint(col.real * scale_grid).astype(np.int64)
        im_int[:, j] = np.rint(col.imag * scale_grid).astype(np.int64)
    return re_int, im_int


def _ints_to_p61_answer(re_int: np.ndarray, im_int: np.ndarray) -> dict[str, Any]:
    """Format (d, n) 10^9 integer arrays as exact P61 decimal-string JSON answer."""
    d, n = re_int.shape
    vecs: list[list[list[str]]] = []
    for j in range(n):
        vec: list[list[str]] = []
        for r in range(d):
            rv = int(re_int[r, j])
            iv = int(im_int[r, j])
            vec.append([_fmt_int9(rv), _fmt_int9(iv)])
        vecs.append(vec)
    return {"vectors": vecs}


def _fmt_int9(val: int) -> str:
    if val == 0:
        return "0"
    sign = "-" if val < 0 else ""
    av = abs(val)
    whole, frac = divmod(av, 10**9)
    if frac == 0:
        return f"{sign}{whole}"
    frac_s = f"{frac:09d}".rstrip("0")
    return f"{sign}{whole}.{frac_s}"


def _exact_grid_worst_pair_and_score(
    re_int: np.ndarray,
    im_int: np.ndarray,
) -> tuple[Fraction, list[tuple[int, int]]]:
    """Compute exact rational max |z_i^* z_j|^2 / (||z_i||^2 ||z_j||^2) and bottleneck pairs."""
    d, n = re_int.shape
    re_py = [[int(re_int[r, j]) for r in range(d)] for j in range(n)]
    im_py = [[int(im_int[r, j]) for r in range(d)] for j in range(n)]
    norms = [sum(re_py[j][r] ** 2 + im_py[j][r] ** 2 for r in range(d)) for j in range(n)]

    best_num = 0
    best_den = 1
    ties: list[tuple[int, int]] = []
    for i in range(n):
        ni = norms[i]
        for j in range(i + 1, n):
            dr = sum(re_py[i][r] * re_py[j][r] + im_py[i][r] * im_py[j][r] for r in range(d))
            di = sum(re_py[i][r] * im_py[j][r] - im_py[i][r] * re_py[j][r] for r in range(d))
            num = dr * dr + di * di
            den = ni * norms[j]
            cmp = num * best_den - best_num * den
            if cmp > 0:
                best_num, best_den = num, den
                ties = [(i, j)]
            elif cmp == 0:
                ties.append((i, j))
    return Fraction(best_num, best_den), ties


def _polish_grid_ints(
    re_int: np.ndarray,
    im_int: np.ndarray,
    d: int,
    max_ulp_passes: int,
) -> tuple[np.ndarray, np.ndarray, Fraction, int]:
    re_w = re_int.copy()
    im_w = im_int.copy()
    best_frac, ties = _exact_grid_worst_pair_and_score(re_w, im_w)
    ulp_improvements = 0
    for _pass in range(max_ulp_passes):
        improved = False
        cols_to_try = sorted({c for pair in ties for c in pair})
        for col in cols_to_try:
            for r in range(d):
                for arr in (re_w, im_w):
                    orig = int(arr[r, col])
                    for step in (-1, 1):
                        cand = orig + step
                        if abs(cand) > 10**9:
                            continue
                        arr[r, col] = cand
                        f_new, ties_new = _exact_grid_worst_pair_and_score(re_w, im_w)
                        if f_new < best_frac:
                            best_frac = f_new
                            ties = ties_new
                            orig = cand
                            ulp_improvements += 1
                            improved = True
                        else:
                            arr[r, col] = orig
        if not improved:
            break
    return re_w, im_w, best_frac, ulp_improvements


def quantize_and_polish_p61(
    z_in: np.ndarray,
    d: int,
    n: int,
    max_ulp_passes: int = 8,
) -> dict[str, Any]:
    """Quantize a CP^{d-1} packing to the exact 9-decimal P61 grid, apply greedy 1-ULP coordinate
    polish on active bottleneck pairs, and verify zero-drift via exact BigInt verify_p61.
    """
    re_scaled, im_scaled = _matrix_to_p61_ints(z_in)
    re_best, im_best, best_frac, ulp_improvements = _polish_grid_ints(
        re_scaled, im_scaled, d=d, max_ulp_passes=max_ulp_passes
    )
    # Also test direct unit-norm rounding in [-1, 1] (preserves aligned rational ratios if present)
    z_unit = normalize_cols(z_in)
    re_u = np.rint(z_unit.real * 10**9).astype(np.int64)
    im_u = np.rint(z_unit.imag * 10**9).astype(np.int64)
    if int(np.max(np.abs(re_u))) <= 10**9 and int(np.max(np.abs(im_u))) <= 10**9:
        re_u2, im_u2, frac_u, ulp_u = _polish_grid_ints(re_u, im_u, d=d, max_ulp_passes=max_ulp_passes)
        if frac_u < best_frac:
            re_best, im_best, best_frac, ulp_improvements = re_u2, im_u2, frac_u, ulp_u

    answer = _ints_to_p61_answer(re_best, im_best)
    ok, msg, score_stored, exact_frac = verify_p61(answer, d=d, n=n)
    if not ok or score_stored is None or exact_frac is None:
        raise RuntimeError(f"verify_p61 rejected quantized witness for ({d},{n}): {msg}")
    return {
        "valid": True,
        "d": d,
        "n": n,
        "score_stored": int(score_stored),
        "exact_mu_sq_str": f"{exact_frac.numerator}/{exact_frac.denominator}",
        "mu_float": float(np.sqrt(float(exact_frac))),
        "ulp_improvements": ulp_improvements,
        "answer": answer,
    }
