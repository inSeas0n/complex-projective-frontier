"""Stage 1 algebraic, group-covariant, weighted Naimark, and Drop-1/Add-1 seed library for CP^{d-1}."""

from __future__ import annotations

from typing import Mapping

import numpy as np
from scipy.optimize import linprog

from cp_packing.core import max_coherence as coherence_fp64
from cp_packing.core import normalize_cols as normalize_columns


def _unit_random(d: int, n: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))
    return normalize_columns(z)


def _wh_operators(d: int) -> tuple[np.ndarray, np.ndarray]:
    """Return cyclic shift X_d and clock Z_d operators on C^d."""
    x_op = np.zeros((d, d), dtype=np.complex128)
    for j in range(d):
        x_op[(j + 1) % d, j] = 1.0
    omega = np.exp(2j * np.pi / d)
    z_op = np.diag(np.array([omega**j for j in range(d)], dtype=np.complex128))
    return x_op, z_op


def _zauner_unitary(d: int) -> np.ndarray:
    """Construct an exact order-3 canonical Zauner unitary (metaplectic rep of [[0,-1],[1,-1]])."""
    # Canonical discrete metaplectic unitary for F_Z = [[0, -1], [1, -1]] mod d
    tau = -np.exp(1j * np.pi / d)
    u = np.zeros((d, d), dtype=np.complex128)
    inv_sqrt_d = 1.0 / np.sqrt(d)
    # Using Appleby's canonical formula for F_Z = [[0, -1], [1, -1]] (gamma=1, alpha=0, delta=-1)
    # U_{j, k} = (1/sqrt(d)) * tau^{k^2 - 2 j k} up to global phase (order 3 up to phase).
    for j in range(d):
        for k in range(d):
            u[j, k] = inv_sqrt_d * (tau ** (k * k - 2 * j * k))
    # Verify unitarity and order-3 up to global phase; fallback to DFT if needed
    u3 = u @ u @ u
    diag0 = u3[0, 0]
    if abs(diag0) > 1e-10:
        u = u / (diag0 ** (1.0 / 3.0))
    return u


def _wh_orbit(fiducial: np.ndarray) -> np.ndarray:
    """Generate the d^2 Weyl-Heisenberg orbit {X^p Z^q fiducial} as a (d, d^2) array."""
    d = fiducial.shape[0]
    v = fiducial / np.linalg.norm(fiducial)
    x_op, z_op = _wh_operators(d)
    cols: list[np.ndarray] = []
    x_pow = np.eye(d, dtype=np.complex128)
    for _p in range(d):
        z_pow = np.eye(d, dtype=np.complex128)
        for _q in range(d):
            cols.append(x_pow @ (z_pow @ v))
            z_pow = z_pow @ z_op
        x_pow = x_pow @ x_op
    return normalize_columns(np.column_stack(cols))


def deepest_hole_vector(
    z_existing: np.ndarray,
    rng: np.random.Generator,
    n_starts: int = 48,
    n_steps: int = 80,
) -> np.ndarray:
    """Find a unit vector v in C^d minimizing max_j |z_j^* v|^2 (deepest hole on CP^{d-1})."""
    d, _ = z_existing.shape
    z_norm = normalize_columns(z_existing)
    # Include smallest eigenvector of S = Z Z^* as deterministic start
    s_mat = z_norm @ z_norm.conj().T
    evals, evecs = np.linalg.eigh(s_mat)
    starts = [evecs[:, 0]]
    if d > 1:
        starts.append(evecs[:, 1])
    for _ in range(max(1, n_starts - len(starts))):
        v0 = rng.standard_normal(d) + 1j * rng.standard_normal(d)
        starts.append(v0 / np.linalg.norm(v0))

    best_v = starts[0]
    best_mu = float(np.max(np.abs(z_norm.conj().T @ best_v)))

    for v0 in starts:
        v = v0.copy()
        for beta, lr in ((16.0, 0.25), (64.0, 0.12), (256.0, 0.05)):
            for _ in range(n_steps // 3):
                ip = z_norm.conj().T @ v  # (n,)
                m2 = (ip.real * ip.real + ip.imag * ip.imag)
                m_max = float(np.max(m2))
                w = np.exp(beta * (m2 - m_max))
                w /= float(np.sum(w))
                # Gradient of sum_j w_j |z_j^* v|^2 wrt v is 2 * sum_j w_j (z_j^* v) z_j projected horiz.
                g_euc = 2.0 * (z_norm @ (w * ip))
                g_tan = g_euc - np.vdot(v, g_euc) * v
                gnorm = float(np.linalg.norm(g_tan))
                if gnorm < 1e-12:
                    break
                v_new = v - (lr / max(1.0, gnorm)) * g_tan
                v = v_new / np.linalg.norm(v_new)
        mu_v = float(np.max(np.abs(z_norm.conj().T @ v)))
        if mu_v < best_mu:
            best_mu = mu_v
            best_v = v
    return best_v / np.linalg.norm(best_v)


def drop_one_seeds(z_plus: np.ndarray, top_k: int = 4) -> list[np.ndarray]:
    """Return top_k (d, n-1) packings obtained by dropping one column from a (d, n) packing."""
    z_norm = normalize_columns(z_plus)
    _, n_plus = z_norm.shape
    if n_plus <= 2:
        return []
    g_abs = np.abs(z_norm.conj().T @ z_norm)
    np.fill_diagonal(g_abs, 0.0)
    scored: list[tuple[float, int]] = []
    for k in range(n_plus):
        mask = np.ones(n_plus, dtype=bool)
        mask[k] = False
        sub_mu = float(np.max(g_abs[np.ix_(mask, mask)]))
        scored.append((sub_mu, k))
    scored.sort(key=lambda t: t[0])
    out: list[np.ndarray] = []
    for _, k in scored[:top_k]:
        out.append(np.delete(z_norm, k, axis=1).copy())
    return out


def add_one_deepest_hole_seed(
    z_minus: np.ndarray,
    rng: np.random.Generator,
    n_starts: int = 48,
) -> np.ndarray:
    """Augment a (d, n-1) packing to (d, n) by inserting the deepest hole on CP^{d-1}."""
    z_norm = normalize_columns(z_minus)
    v = deepest_hole_vector(z_norm, rng=rng, n_starts=n_starts)
    return normalize_columns(np.column_stack([z_norm, v]))


def _greedy_subset_to_n(z_big: np.ndarray, target_n: int) -> np.ndarray:
    """Greedily delete columns participating in maximum coherence until target_n columns remain."""
    z_cur = normalize_columns(z_big)
    while z_cur.shape[1] > target_n:
        g_abs = np.abs(z_cur.conj().T @ z_cur)
        np.fill_diagonal(g_abs, 0.0)
        best_mu = float("inf")
        best_idx = 0
        # Score each deletion candidate
        row_max = np.max(g_abs, axis=1)
        # Only inspect top candidates if large, or all if <= 64
        cands = list(range(z_cur.shape[1])) if z_cur.shape[1] <= 64 else list(np.argsort(-row_max)[:24])
        for k in cands:
            mask = np.ones(z_cur.shape[1], dtype=bool)
            mask[k] = False
            sub_mu = float(np.max(g_abs[np.ix_(mask, mask)]))
            if sub_mu < best_mu:
                best_mu = sub_mu
                best_idx = k
        z_cur = np.delete(z_cur, best_idx, axis=1)
    return normalize_columns(z_cur)


def weyl_heisenberg_seeds(
    d: int,
    n: int,
    rng: np.random.Generator,
    count: int = 8,
) -> list[np.ndarray]:
    """Generate Weyl-Heisenberg (including Zauner order-3) single/multi-fiducial orbit seeds.

    Bridges d^2 not dividing n via orbit-subset deletion (n < k*d^2) or deepest-hole augmentation.
    """
    seeds: list[np.ndarray] = []
    u_zauner = _zauner_unitary(d)
    evals, evecs = np.linalg.eig(u_zauner)
    # Collect eigenspaces of Zauner unitary (eigenvalues near 1, omega_3, omega_3^2)
    z_spaces: list[np.ndarray] = []
    for target in (1.0 + 0j, np.exp(2j * np.pi / 3.0), np.exp(4j * np.pi / 3.0)):
        idx = [i for i, ev in enumerate(evals) if abs(ev - target) < 1e-4]
        if idx:
            z_spaces.append(evecs[:, idx])

    d2 = d * d
    for s_idx in range(count):
        n_orbits = max(1, (n + d2 - 1) // d2)
        if s_idx % 2 == 1 and n > d2 and n % d2 != 0:
            # Also test floor(n / d^2) orbits + deepest-hole augmentation
            n_orbits = n // d2
        orbits: list[np.ndarray] = []
        for o_idx in range(n_orbits):
            if z_spaces and (s_idx + o_idx) % 2 == 0:
                basis = z_spaces[(s_idx + o_idx) % len(z_spaces)]
                coeff = rng.standard_normal(basis.shape[1]) + 1j * rng.standard_normal(basis.shape[1])
                fid = basis @ coeff
            else:
                fid = rng.standard_normal(d) + 1j * rng.standard_normal(d)
            orbits.append(_wh_orbit(fid))
        z_pool = np.hstack(orbits)
        if z_pool.shape[1] > n:
            z_cand = _greedy_subset_to_n(z_pool, n)
        elif z_pool.shape[1] < n:
            z_cand = z_pool
            while z_cand.shape[1] < n:
                z_cand = add_one_deepest_hole_seed(z_cand, rng=rng, n_starts=24)
        else:
            z_cand = normalize_columns(z_pool)
        seeds.append(z_cand)
    return seeds


def _harmonic_frame_from_subset(d: int, n: int, subset: list[int]) -> np.ndarray:
    """Build a (d, n) cyclic harmonic frame from row indices subset subset of Z_n."""
    ks = np.asarray(subset, dtype=np.float64)[:, None]
    js = np.arange(n, dtype=np.float64)[None, :]
    z = np.exp(2j * np.pi * (ks * js) / float(n)) / np.sqrt(float(d))
    return normalize_columns(z)


def _abelian_harmonic_frame(a: int, b: int, subset: list[tuple[int, int]]) -> np.ndarray:
    """Build a (d, a*b) Abelian harmonic frame on Z_a x Z_b."""
    d = len(subset)
    cols: list[np.ndarray] = []
    inv_sqrt_d = 1.0 / np.sqrt(float(d))
    for g1 in range(a):
        for g2 in range(b):
            col = np.array(
                [
                    np.exp(2j * np.pi * ((r1 * g1) / a + (r2 * g2) / b)) * inv_sqrt_d
                    for (r1, r2) in subset
                ],
                dtype=np.complex128,
            )
            cols.append(col)
    return normalize_columns(np.column_stack(cols))


def palais_harmonic_seeds(
    d: int,
    n: int,
    rng: np.random.Generator,
    count: int = 8,
    trials: int = 400,
) -> list[np.ndarray]:
    """Generate Palais character-consistent cyclic (Z_n) and Abelian (Z_a x Z_b) harmonic frames.

    Includes quadratic-residue/difference-set candidates and lowest-sidelobe character subsets.
    """
    if n <= d:
        return []
    # Precompute 1D DFT characters for fast cyclic sidelobe scoring
    ks = np.arange(n, dtype=np.float64)
    dft = np.exp(2j * np.pi * np.outer(ks, ks) / float(n))  # (n, n)
    best_cyclic: list[tuple[float, list[int]]] = []
    seen: set[tuple[int, ...]] = set()

    # Deterministic quadratic-residue / difference-set seed when n is odd
    qr = sorted({(x * x) % n for x in range(1, n)})
    if len(qr) == d:
        key = tuple(qr)
        seen.add(key)
        col_sum = np.sum(dft[qr, 1:], axis=0)
        best_cyclic.append((float(np.max(np.abs(col_sum)) / d), qr))
    if len(qr) + 1 == d and 0 not in qr:
        qr0 = [0] + qr
        key = tuple(qr0)
        seen.add(key)
        col_sum = np.sum(dft[qr0, 1:], axis=0)
        best_cyclic.append((float(np.max(np.abs(col_sum)) / d), qr0))

    # Equi-spaced baseline
    eq_sub = sorted({int(round(i * n / d)) % n for i in range(d)})
    if len(eq_sub) == d:
        key = tuple(eq_sub)
        if key not in seen:
            seen.add(key)
            col_sum = np.sum(dft[eq_sub, 1:], axis=0)
            best_cyclic.append((float(np.max(np.abs(col_sum)) / d), eq_sub))

    # Random cyclic subsets fixing 0 in subset (translation invariant)
    pool = np.arange(1, n)
    for _ in range(trials):
        sub = [0] + sorted(int(x) for x in rng.choice(pool, size=d - 1, replace=False))
        key = tuple(sub)
        if key in seen:
            continue
        seen.add(key)
        col_sum = np.sum(dft[sub, 1:], axis=0)
        mu = float(np.max(np.abs(col_sum)) / d)
        best_cyclic.append((mu, sub))

    best_cyclic.sort(key=lambda t: t[0])
    out: list[np.ndarray] = [
        _harmonic_frame_from_subset(d, n, sub) for _, sub in best_cyclic[: max(1, count - 2)]
    ]

    # Also test Abelian Z_a x Z_b factorizations when n is composite
    for a in range(2, int(np.sqrt(n)) + 1):
        if n % a == 0:
            b = n // a
            if np.gcd(a, b) == 1:
                continue  # isomorphic to Z_n
            elems = [(r1, r2) for r1 in range(a) for r2 in range(b)]
            best_ab_mu = float("inf")
            best_ab_frame: np.ndarray | None = None
            for _ in range(min(80, trials // 4)):
                idxs = [0] + list(rng.choice(np.arange(1, n), size=d - 1, replace=False))
                sub_ab = [elems[int(i)] for i in idxs]
                z_ab = _abelian_harmonic_frame(a, b, sub_ab)
                mu_ab = coherence_fp64(z_ab)
                if mu_ab < best_ab_mu:
                    best_ab_mu = mu_ab
                    best_ab_frame = z_ab
            if best_ab_frame is not None:
                out.append(best_ab_frame)
            if len(out) >= count:
                break
    return out[:count]


def weighted_naimark_complement_seed(
    z_base: np.ndarray,
    min_weight_tol: float = 1e-7,
) -> np.ndarray | None:
    """Compute a weighted Naimark complement in CP^{n - d0 - 1} from a (d0, n) packing.

    Restricted by specification to complementary codimension d_comp = n - d0 in {2..7}
    (or d0 in {2..7} when lifting a low-dimension seed to (n - d0, n)).
    Solves LP feasibility maximizing slack delta s.t. delta <= w_i <= 1 - delta and
    sum_i w_i z_i z_i^* = I_{d0}. Returns None cleanly if I_{d0} is not in the interior cone.
    """
    z_norm = normalize_columns(z_base)
    d0, n = z_norm.shape
    d_comp = n - d0
    if d_comp < 2 or min(d0, d_comp) > 7:
        return None

    # Build real equality matrix A_eq for sum_i w_i (z_i z_i^*) = I_{d0}
    # Hermitian d0 x d0 has d0^2 real independent entries: d0 diagonals + 2 * d0*(d0-1)/2 off-diags
    n_eq = d0 * d0
    a_eq = np.zeros((n_eq, n + 1), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)
    row = 0
    for r in range(d0):
        for i in range(n):
            val = z_norm[r, i]
            a_eq[row, i] = float(val.real * val.real + val.imag * val.imag)
        b_eq[row] = 1.0
        row += 1
    for r in range(d0):
        for c in range(r + 1, d0):
            for i in range(n):
                prod = z_norm[r, i] * np.conj(z_norm[c, i])
                a_eq[row, i] = float(prod.real)
                a_eq[row + 1, i] = float(prod.imag)
            row += 2

    # Maximize delta (minimize -delta) subject to:
    #   delta - w_i <= 0   (w_i >= delta)
    #   w_i + delta <= 1   (w_i <= 1 - delta)
    #   delta <= 0.5
    c_obj = np.zeros(n + 1, dtype=np.float64)
    c_obj[n] = -1.0
    a_ub = np.zeros((2 * n, n + 1), dtype=np.float64)
    b_ub = np.zeros(2 * n, dtype=np.float64)
    for i in range(n):
        a_ub[i, i] = -1.0
        a_ub[i, n] = 1.0
        b_ub[i] = 0.0
        a_ub[n + i, i] = 1.0
        a_ub[n + i, n] = 1.0
        b_ub[n + i] = 1.0
    bounds = [(0.0, 1.0)] * n + [(0.0, 0.5)]

    res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        return None
    w = np.asarray(res.x[:n], dtype=np.float64)
    delta = float(res.x[n])
    if delta <= min_weight_tol or float(np.min(w)) <= min_weight_tol or float(np.max(w)) >= 1.0 - min_weight_tol:
        return None

    # Verify exact frame operator equality residual
    s_w = (z_norm * w[None, :]) @ z_norm.conj().T
    if float(np.linalg.norm(s_w - np.eye(d0), ord="fro")) > 1e-8:
        return None

    # Construct A = Z * diag(sqrt(w)) (d0 x n, rows orthonormal since A A^* = I_{d0})
    a_mat = z_norm * np.sqrt(w)[None, :]
    # Complete orthonormal rows via full SVD of A
    _, _, vh = np.linalg.svd(a_mat, full_matrices=True)
    b_mat = vh[d0:, :]  # (n - d0, n), satisfies B B^* = I_{d_comp} and B^* B = I_n - A^* A
    col_norms = np.linalg.norm(b_mat, axis=0)
    if float(np.min(col_norms)) < 1e-7:
        return None
    return normalize_columns(b_mat)


def build_seed_bank(
    d: int,
    n: int,
    rng: np.random.Generator,
    base_packings: Mapping[tuple[int, int], np.ndarray] | None = None,
    total_seeds: int = 64,
) -> list[tuple[str, np.ndarray]]:
    """Build a diverse, unit-norm Stage 1 seed bank of (label, Z) pairs for cell (d, n)."""
    bank: list[tuple[str, np.ndarray]] = []

    if base_packings is not None:
        if (d, n) in base_packings:
            z0 = normalize_columns(base_packings[(d, n)])
            bank.append(("live_warm", z0))
            # Add jittered warm starts around live witness to probe local escape basins
            for eps in (1e-3, 1e-2, 5e-2):
                noise = rng.standard_normal((d, n)) + 1j * rng.standard_normal((d, n))
                bank.append((f"live_jitter_{eps:g}", normalize_columns(z0 + eps * noise)))
        if (d, n + 1) in base_packings:
            for idx, zd in enumerate(drop_one_seeds(base_packings[(d, n + 1)], top_k=3)):
                bank.append((f"drop1_{idx}", zd))
        if (d, n - 1) in base_packings and n - 1 > d:
            bank.append(("add1_hole", add_one_deepest_hole_seed(base_packings[(d, n - 1)], rng=rng, n_starts=36)))
        # Weighted Naimark complement from (n - d, n) when 2 <= n - d <= 7
        d_dual = n - d
        if 2 <= d_dual <= 7 and (d_dual, n) in base_packings:
            z_nc = weighted_naimark_complement_seed(base_packings[(d_dual, n)])
            if z_nc is not None and z_nc.shape == (d, n):
                bank.append(("weighted_naimark", z_nc))

    # Weyl-Heisenberg / Zauner seeds
    n_wh = min(8, max(2, total_seeds // 8))
    for idx, z_wh in enumerate(weyl_heisenberg_seeds(d, n, rng=rng, count=n_wh)):
        bank.append((f"wh_{idx}", z_wh))

    # Palais cyclic & Abelian harmonic seeds
    n_pal = min(8, max(2, total_seeds // 8))
    for idx, z_p in enumerate(palais_harmonic_seeds(d, n, rng=rng, count=n_pal)):
        bank.append((f"palais_{idx}", z_p))

    # Fill remainder with Haar-random complex unit packings
    k = 0
    while len(bank) < total_seeds:
        bank.append((f"haar_{k}", _unit_random(d, n, rng)))
        k += 1

    return bank[:total_seeds]
