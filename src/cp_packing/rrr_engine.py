"""CPU-batched AVX-512 Elser RRR (Relaxed-Reflect-Reflect) solver for CP^{d-1} packings.

Strictly CPU-only (`numpy.linalg.eigh`) to honor Mechanical Wall #1 (zero cuSOLVER/toolkit coupling).
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from cp_packing.core import max_coherence, normalize_cols, smooth_minimax_eval_and_grad


def project_simplex_batch(v: np.ndarray, total: float) -> np.ndarray:
    """Exact Euclidean projection of each row of `v` (shape (B, d)) onto {x >= 0, sum x = total}."""
    u = np.sort(v, axis=-1)[:, ::-1]
    cssv = np.cumsum(u, axis=-1) - float(total)
    ind = np.arange(1, v.shape[-1] + 1, dtype=np.float64)[None, :]
    cond = (u - cssv / ind) > 0.0
    # Handle all-false edge case safely (always at least index 0 true if total > 0, guard anyway)
    rho = np.maximum(np.sum(cond, axis=-1) - 1, 0)
    theta = cssv[np.arange(v.shape[0]), rho] / (rho + 1.0)
    return np.maximum(v - theta[:, None], 0.0)


def project_coherence_batch(h_batch: np.ndarray, mu_cap: float | np.ndarray) -> np.ndarray:
    """Project Hermitian matrices (B, n, n) onto {H = H^*, H_ii = 1, |H_ij| <= mu_cap}."""
    h = 0.5 * (h_batch + np.conj(np.swapaxes(h_batch, -1, -2)))
    b, n, _ = h.shape
    mag = np.abs(h)
    if np.ndim(mu_cap) == 0:
        cap = np.full((b, 1, 1), float(mu_cap), dtype=np.float64)
    else:
        cap = np.asarray(mu_cap, dtype=np.float64).reshape(b, 1, 1)
    scale = np.where(mag > cap, cap / np.maximum(mag, 1e-30), 1.0)
    out = h * scale
    diag_idx = np.arange(n)
    out[:, diag_idx, diag_idx] = 1.0 + 0.0j
    return out


def project_rank_d_psd_batch(h_batch: np.ndarray, d: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact Frobenius projection of Hermitian (B, n, n) onto {rank <= d, PSD, trace = n}.

    Returns (H_proj, top_evals_proj, top_evecs) where top_evecs has shape (B, n, d).
    """
    h = 0.5 * (h_batch + np.conj(np.swapaxes(h_batch, -1, -2)))
    n = h.shape[-1]
    evals, evecs = np.linalg.eigh(h)  # ascending eigenvalues
    top_evals = evals[:, -d:]  # (B, d)
    top_evecs = evecs[:, :, -d:]  # (B, n, d)
    proj_evals = project_simplex_batch(top_evals, total=float(n))
    # Reconstruct V @ diag(proj_evals) @ V^*
    scaled_v = top_evecs * proj_evals[:, None, :]
    h_proj = np.matmul(scaled_v, np.conj(np.swapaxes(top_evecs, -1, -2)))
    h_proj = 0.5 * (h_proj + np.conj(np.swapaxes(h_proj, -1, -2)))
    return h_proj, proj_evals, top_evecs


def extract_frames_from_psd(proj_evals: np.ndarray, top_evecs: np.ndarray) -> np.ndarray:
    """Extract column-unit-normalized (B, d, n) complex frames from rank-d PSD factors."""
    # Factor Z = diag(sqrt(lambda)) @ V^* -> shape (B, d, n)
    sqrt_lam = np.sqrt(np.maximum(proj_evals, 0.0))
    z_batch = sqrt_lam[:, :, None] * np.conj(np.swapaxes(top_evecs, -1, -2))
    norms = np.linalg.norm(z_batch, axis=1, keepdims=True)
    # Guard degenerate zero-norm column
    safe_norms = np.where(norms > 1e-15, norms, 1.0)
    z_batch = z_batch / safe_norms
    return z_batch


@dataclass
class RRRResult:
    best_z: np.ndarray
    best_mu: float
    all_z: np.ndarray
    all_mu: np.ndarray
    final_residuals: np.ndarray
    iters_run: int


def run_rrr_batch(
    z_init_batch: np.ndarray,
    d: int,
    mu_caps: float | np.ndarray,
    beta: float = 0.55,
    n_iters: int = 800,
    eval_every: int = 40,
    tol_residual: float = 1e-9,
) -> RRRResult:
    """Run CPU-batched Elser RRR across `B` initial (d, n) complex frames.

    Update rule: H <- H + beta * (P_d(2 P_S(H) - H) - P_S(H)).
    Every `eval_every` iterations extracts exact rank-d column-normalized Z and tracks best mu(Z).
    """
    z0 = np.asarray(z_init_batch, dtype=np.complex128)
    if z0.ndim == 2:
        z0 = z0[None, :, :]
    b, d_in, n = z0.shape
    if d_in != d:
        raise ValueError(f"Expected d={d}, got shape {z0.shape}")

    # Normalize initial frames and form Gram matrices H_0 = Z^* Z
    norms = np.linalg.norm(z0, axis=1, keepdims=True)
    z0 = z0 / np.maximum(norms, 1e-15)
    h = np.matmul(np.conj(np.swapaxes(z0, -1, -2)), z0)

    best_z_per = z0.copy()
    best_mu_per = np.array([max_coherence(z0[k]) for k in range(b)], dtype=np.float64)
    residuals = np.full(b, np.inf, dtype=np.float64)
    iters_done = 0

    for it in range(1, n_iters + 1):
        iters_done = it
        ps = project_coherence_batch(h, mu_caps)
        reflected = 2.0 * ps - h
        pd_ref, evals_ref, evecs_ref = project_rank_d_psd_batch(reflected, d)
        diff = pd_ref - ps
        h = h + float(beta) * diff

        if it % eval_every == 0 or it == n_iters:
            residuals = np.linalg.norm(diff.reshape(b, -1), axis=1) / float(n)
            # Extract candidate frames from P_d(P_S(H)) as well as pd_ref
            _, evals_ps, evecs_ps = project_rank_d_psd_batch(ps, d)
            z_cand_1 = extract_frames_from_psd(evals_ps, evecs_ps)
            z_cand_2 = extract_frames_from_psd(evals_ref, evecs_ref)
            for k in range(b):
                mu1 = max_coherence(z_cand_1[k])
                if mu1 < best_mu_per[k]:
                    best_mu_per[k] = mu1
                    best_z_per[k] = z_cand_1[k]
                mu2 = max_coherence(z_cand_2[k])
                if mu2 < best_mu_per[k]:
                    best_mu_per[k] = mu2
                    best_z_per[k] = z_cand_2[k]
            if float(np.max(residuals)) < tol_residual:
                break

    best_idx = int(np.argmin(best_mu_per))
    return RRRResult(
        best_z=normalize_cols(best_z_per[best_idx]),
        best_mu=float(best_mu_per[best_idx]),
        all_z=best_z_per,
        all_mu=best_mu_per,
        final_residuals=residuals,
        iters_run=iters_done,
    )


def run_rrr_adaptive_search(
    z_seeds: list[np.ndarray],
    d: int,
    mu_lower_bound: float,
    mu_upper_hint: float,
    betas: tuple[float, ...] = (0.45, 0.65),
    n_iters: int = 900,
    eval_every: int = 50,
) -> RRRResult:
    """Sweep Elser RRR across multiple target coherence caps between mu_lb and mu_upper_hint."""
    if not z_seeds:
        raise ValueError("z_seeds must be non-empty")
    z_arr = np.stack([normalize_cols(z) for z in z_seeds], axis=0)
    b = z_arr.shape[0]

    # Spread target caps across [mu_lb, mu_upper_hint] so replicas probe tight & slightly slack caps
    lo = max(mu_lower_bound, 1e-4)
    hi = max(mu_upper_hint, lo + 1e-3)
    alphas = np.linspace(0.0, 0.85, b)
    caps = lo + alphas * (hi - lo)

    best_overall: RRRResult | None = None
    all_zs: list[np.ndarray] = []
    all_mus: list[np.ndarray] = []
    all_res: list[np.ndarray] = []

    for beta in betas:
        res = run_rrr_batch(
            z_arr,
            d=d,
            mu_caps=caps,
            beta=beta,
            n_iters=n_iters,
            eval_every=eval_every,
        )
        all_zs.append(res.all_z)
        all_mus.append(res.all_mu)
        all_res.append(res.final_residuals)
        if best_overall is None or res.best_mu < best_overall.best_mu:
            best_overall = res

    assert best_overall is not None
    # Second focused polish pass around the newly found best_mu with tighter caps
    best_mu_1 = best_overall.best_mu
    if best_mu_1 > lo + 1e-7:
        top_k = min(b, max(4, b // 2))
        cat_z = np.concatenate(all_zs, axis=0)
        cat_mu = np.concatenate(all_mus, axis=0)
        order = np.argsort(cat_mu)[:top_k]
        caps_2 = np.linspace(lo, max(lo + 1e-6, best_mu_1 - 0.1 * (best_mu_1 - lo)), top_k)
        res2 = run_rrr_batch(
            cat_z[order],
            d=d,
            mu_caps=caps_2,
            beta=0.55,
            n_iters=n_iters,
            eval_every=eval_every,
        )
        all_zs.append(res2.all_z)
        all_mus.append(res2.all_mu)
        all_res.append(res2.final_residuals)
        if res2.best_mu < best_overall.best_mu:
            best_overall = res2

    cat_z_all = np.concatenate(all_zs, axis=0)
    cat_mu_all = np.concatenate(all_mus, axis=0)
    cat_res_all = np.concatenate(all_res, axis=0)
    best_idx = int(np.argmin(cat_mu_all))
    return RRRResult(
        best_z=normalize_cols(cat_z_all[best_idx]),
        best_mu=float(cat_mu_all[best_idx]),
        all_z=cat_z_all,
        all_mu=cat_mu_all,
        final_residuals=cat_res_all,
        iters_run=best_overall.iters_run,
    )


def cpu_riemannian_polish(
    z_init: np.ndarray,
    beta_schedule: tuple[float, ...] = (40.0, 200.0, 1000.0, 5000.0),
    steps_per_stage: int = 180,
) -> tuple[np.ndarray, float]:
    """CPU FP64 Riemannian Barzilai-Borwein smooth-minimax refinement on CP^{d-1}."""
    z = normalize_cols(z_init)
    best_z = z.copy()
    best_mu = max_coherence(z)

    for beta in beta_schedule:
        val, grad, mu_cur = smooth_minimax_eval_and_grad(z, beta)
        if mu_cur < best_mu:
            best_mu = mu_cur
            best_z = z.copy()
        step = 0.25 / max(1.0, float(np.linalg.norm(grad)))
        z_prev = z.copy()
        g_prev = grad.copy()
        have_prev = False

        for _ in range(steps_per_stage):
            gnorm = float(np.linalg.norm(grad))
            if gnorm < 1e-13:
                break
            if have_prev:
                # Transport s and g_prev to current tangent space at z
                s_raw = z - z_prev
                ip_s = np.sum(np.conj(z) * s_raw, axis=0, keepdims=True)
                s_vec = s_raw - z * ip_s
                ip_gp = np.sum(np.conj(z) * g_prev, axis=0, keepdims=True)
                g_prev_t = g_prev - z * ip_gp
                y_vec = grad - g_prev_t
                sy = float(np.real(np.vdot(s_vec, y_vec)))
                ss = float(np.real(np.vdot(s_vec, s_vec)))
                if sy > 1e-12 * np.sqrt(max(ss, 1e-30) * max(float(np.real(np.vdot(y_vec, y_vec))), 1e-30)):
                    step = float(np.clip(ss / sy, 1e-7, 2.0))
                else:
                    step = min(step * 0.5, 0.2 / max(1.0, gnorm))

            # Armijo backtracking line search on CP^{d-1}
            alpha = step
            accepted = False
            g_sq = gnorm * gnorm
            for _bt in range(14):
                z_try = normalize_cols(z - alpha * grad)
                val_try, grad_try, mu_try = smooth_minimax_eval_and_grad(z_try, beta)
                if val_try <= val - 1e-4 * alpha * g_sq or mu_try < mu_cur:
                    z_prev = z
                    g_prev = grad
                    z = z_try
                    val = val_try
                    grad = grad_try
                    mu_cur = mu_try
                    have_prev = True
                    accepted = True
                    if mu_cur < best_mu:
                        best_mu = mu_cur
                        best_z = z.copy()
                    break
                alpha *= 0.5
            if not accepted:
                break

    return best_z, best_mu
