"""Core mathematical primitives, exact BigInt P61 verification, bounds, I/O, and fail-open Connectome hooks.

Convention (pinned throughout the repository):
  - A complex projective packing is Z in C^{d x n} whose columns z_0, ..., z_{n-1} are unit vectors in C^d.
  - Inner product is conjugate-linear in the first slot: c_{ij} = <z_i, z_j> = z_i^* z_j.
  - Gram matrix G = Z^* Z in H_n has entries G_{ij} = c_{ij}.
  - Frame operator S = Z Z^* in H_d has trace n (uniformly tight iff S = (n/d) I_d).
"""

from __future__ import annotations

import hashlib
import importlib
import json
import math
import os
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np


def normalize_cols(Z: np.ndarray) -> np.ndarray:
    """Normalize columns of Z (shape (..., d, n)) to unit Euclidean norm."""
    arr = np.asarray(Z, dtype=np.complex128)
    norms = np.linalg.norm(arr, axis=-2, keepdims=True)
    return arr / np.maximum(norms, 1e-30)


def gram_matrix(Z: np.ndarray) -> np.ndarray:
    """Return Hermitian Gram matrix G = Z^* Z of shape (n, n) with G[i, j] = z_i^* z_j."""
    Zu = normalize_cols(Z)
    return Zu.conj().T @ Zu


def frame_operator(Z: np.ndarray) -> np.ndarray:
    """Return Hermitian frame operator S = Z Z^* of shape (d, d)."""
    Zu = normalize_cols(Z)
    return Zu @ Zu.conj().T


def max_coherence(Z: np.ndarray) -> float:
    """Compute exact FP64 coherence mu(Z) = max_{i<j} |z_i^* z_j| for Z of shape (d, n)."""
    G = gram_matrix(Z)
    absG = np.abs(G)
    np.fill_diagonal(absG, 0.0)
    return float(np.max(absG))


def max_coherence_sq(Z: np.ndarray) -> float:
    """Compute exact FP64 squared coherence mu(Z)^2 = max_{i<j} |z_i^* z_j|^2."""
    G = gram_matrix(Z)
    M2 = G.real * G.real + G.imag * G.imag
    np.fill_diagonal(M2, 0.0)
    return float(np.max(M2))


def tightness_metrics(Z: np.ndarray) -> dict[str, Any]:
    """Compute eigenvalues of S = Z Z^*, relative spread, and frame potential sum |G_ij|^2."""
    Zu = normalize_cols(Z)
    d, n = Zu.shape
    S = Zu @ Zu.conj().T
    S = 0.5 * (S + S.conj().T)
    eigs = np.linalg.eigvalsh(S)
    target = n / d
    rel_spread = float((eigs[-1] - eigs[0]) / target)
    is_tight = bool(rel_spread < 1e-6)
    frame_pot = float(np.sum(eigs * eigs))
    return {
        "eigs": [float(x) for x in eigs],
        "target_eig": float(target),
        "rel_spread": rel_spread,
        "is_tight": is_tight,
        "frame_potential": frame_pot,
        "welch_frame_potential": float(n * n / d),
    }


def bargmann_3cycles(Z: np.ndarray, active_tol: float = 1e-4) -> dict[str, Any]:
    """Compute Bargmann 3-cycle invariants G_{ij} G_{jk} G_{ki} on active triangles and all triples."""
    G = gram_matrix(Z)
    n = G.shape[0]
    absG = np.abs(G)
    np.fill_diagonal(absG, 0.0)
    mu = float(np.max(absG))
    thresh = mu - active_tol

    active_im: list[float] = []
    max_abs_im_all = 0.0
    max_abs_im_active = 0.0
    active_tri_count = 0

    for i in range(n):
        for j in range(i + 1, n):
            g_ij = G[i, j]
            ij_act = absG[i, j] >= thresh
            for k in range(j + 1, n):
                b = g_ij * G[j, k] * G[k, i]
                im_abs = abs(float(b.imag))
                if im_abs > max_abs_im_all:
                    max_abs_im_all = im_abs
                if ij_act and absG[j, k] >= thresh and absG[i, k] >= thresh:
                    active_tri_count += 1
                    active_im.append(im_abs)
                    if im_abs > max_abs_im_active:
                        max_abs_im_active = im_abs

    active_im.sort()
    return {
        "mu": mu,
        "max_abs_im_all": max_abs_im_all,
        "max_abs_im_active": max_abs_im_active,
        "active_triangle_count": active_tri_count,
        "is_genuinely_complex": bool(max_abs_im_all > 1e-6),
        "sorted_active_im": active_im,
    }


def basin_fingerprint(Z: np.ndarray, active_tol: float = 1e-4) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Gauge-invariant basin fingerprint under U(d) x U(1)^n x S_n.

    Returns (sorted |G_ij| for i<j, sorted eig(S), sorted |Im(G_ij G_jk G_ki)| on active triangles).
    """
    Zu = normalize_cols(Z)
    G = Zu.conj().T @ Zu
    n = G.shape[0]
    iu, ju = np.triu_indices(n, k=1)
    abs_off = np.sort(np.abs(G[iu, ju]))
    S = Zu @ Zu.conj().T
    S = 0.5 * (S + S.conj().T)
    eigs = np.linalg.eigvalsh(S)
    b_info = bargmann_3cycles(Zu, active_tol=active_tol)
    active_im = np.asarray(b_info["sorted_active_im"], dtype=np.float64)
    return abs_off, eigs, active_im


def basins_equivalent(
    fp1: tuple[np.ndarray, np.ndarray, np.ndarray],
    fp2: tuple[np.ndarray, np.ndarray, np.ndarray],
    tol: float = 1e-6,
) -> bool:
    """Check if two gauge-invariant basin fingerprints match within tol (l_inf)."""
    if fp1[0].shape != fp2[0].shape or fp1[1].shape != fp2[1].shape:
        return False
    if float(np.max(np.abs(fp1[0] - fp2[0]))) > tol:
        return False
    if float(np.max(np.abs(fp1[1] - fp2[1]))) > tol:
        return False
    if fp1[2].shape == fp2[2].shape and fp1[2].size > 0:
        if float(np.max(np.abs(fp1[2] - fp2[2]))) > max(tol, 1e-5):
            return False
    elif abs(fp1[2].size - fp2[2].size) > 0:
        # Active triangle count can differ slightly near active_tol; treat huge gap as distinct
        if max(fp1[2].size, fp2[2].size) > 0:
            max_im1 = float(np.max(fp1[2])) if fp1[2].size else 0.0
            max_im2 = float(np.max(fp2[2])) if fp2[2].size else 0.0
            if abs(max_im1 - max_im2) > 1e-4:
                return False
    return True


def basin_hash(Z: np.ndarray, decimals: int = 5) -> str:
    """Short deterministic SHA-256 hex digest of rounded gauge-invariant basin fingerprint."""
    abs_off, eigs, active_im = basin_fingerprint(Z)
    payload = {
        "g": [round(float(x), decimals) for x in abs_off],
        "s": [round(float(x), decimals) for x in eigs],
        "b": [round(float(x), max(3, decimals - 1)) for x in active_im[:64]],
    }
    raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:16]


def smooth_minimax_eval_and_grad(Z: np.ndarray, beta: float) -> tuple[float, np.ndarray, float]:
    """Exact CPU FP64 evaluation of max-shifted LogSumExp smooth minimax objective and horizontal CP^{d-1} gradient.

    Objective:
      f_beta(Z) = m2 + (1 / beta) * log( sum_{i<j} exp(beta * (|c_{ij}|^2 - m2)) )
      where c_{ij} = z_i^* z_j and m2 = max_{i<j} |c_{ij}|^2.
    Horizontal gradient (column i):
      grad_{z_i} f_beta(Z) = 2 * sum_{j != i} w_{ij} * (conj(c_{ij}) * z_j - |c_{ij}|^2 * z_i)
      where w_{ij} = w_{ji} = exp(beta * (|c_{ij}|^2 - m2)) / sum_{a<b} exp(beta * (|c_{ab}|^2 - m2)).
    Returns (f_val, grad_Z of shape (d, n), exact_mu).
    """
    Zu = normalize_cols(Z)
    d, n = Zu.shape
    G = Zu.conj().T @ Zu  # G[i, j] = z_i^* z_j
    M2 = G.real * G.real + G.imag * G.imag
    M2_off = M2.copy()
    np.fill_diagonal(M2_off, -1.0)
    m2 = float(np.max(M2_off))
    exact_mu = math.sqrt(max(m2, 0.0))

    # Max-shifted exponentials over i != j
    shifted = beta * (M2_off - m2)
    E = np.exp(np.clip(shifted, -700.0, 0.0))
    np.fill_diagonal(E, 0.0)
    # sum_{i<j} E[i, j] = 0.5 * sum_{i!=j} E[i, j]
    Z_sum = 0.5 * float(np.sum(E))
    f_val = m2 + math.log(max(Z_sum, 1e-300)) / beta

    W = E / max(Z_sum, 1e-300)  # symmetric, W_ii = 0, sum_{i<j} W_ij = 1
    # Term 1: col i is sum_j W[i, j] * conj(G[i, j]) * z_j = (Z @ (W * G))[:, i]
    term1 = Zu @ (W * G)
    # Term 2: col i is (sum_j W[i, j] * M2[i, j]) * z_i
    w_m2 = np.sum(W * M2, axis=1)  # shape (n,)
    grad = 2.0 * (term1 - Zu * w_m2[None, :])
    # Numerical safety: project out tiny O(1e-16) radial+phase residual
    inner = np.sum(Zu.conj() * grad, axis=0, keepdims=True)
    grad = grad - Zu * inner
    return f_val, grad, exact_mu


# ============================================================================
# Analytic Lower Bounds on CP^{d-1}
# ============================================================================


def welch_bound(d: int, n: int) -> float:
    """Complex Welch / Rankin simplex bound: sqrt((n - d) / (d * (n - 1)))."""
    if n <= d:
        return 0.0
    return math.sqrt((n - d) / (d * (n - 1)))


def orthoplex_bound(d: int, n: int) -> float:
    """Complex Orthoplex bound: 1 / sqrt(d) for n > d^2."""
    if n > d * d:
        return 1.0 / math.sqrt(d)
    return 0.0


def levenshtein2_bound(d: int, n: int) -> float:
    """Level-2 Complex Levenshtein bound: sqrt((2n - d(d+1)) / ((d+1)(n-d))) for n > d(d+1)/2."""
    num = 2 * n - d * (d + 1)
    if num <= 0 or n <= d:
        return 0.0
    return math.sqrt(num / ((d + 1) * (n - d)))


def bukh_cox_bound(d: int, n: int) -> float:
    """Complex Bukh-Cox bound (arXiv:1803.02949) for n > d."""
    if n <= d:
        return 0.0
    k = n - d
    denom = n * (1.0 + (k - 1) * math.sqrt(k + 1.0)) - k * k
    if denom <= 0.0:
        return 0.0
    return (k * k) / denom


def hamming_ball_bound(d: int, n: int) -> float:
    """Disjoint geodesic ball / Hamming volume bound on CP^{d-1}: mu >= 1 - 2 * n^{-1/(d-1)}."""
    if d < 2 or n <= 2:
        return 0.0
    val = 1.0 - 2.0 * (n ** (-1.0 / (d - 1)))
    return max(0.0, val)


def analytic_lower_bounds(d: int, n: int) -> dict[str, Any]:
    """Return all elementary analytic lower bounds and their maximum."""
    b_welch = welch_bound(d, n)
    b_orth = orthoplex_bound(d, n)
    b_lev2 = levenshtein2_bound(d, n)
    b_bc = bukh_cox_bound(d, n)
    b_ham = hamming_ball_bound(d, n)
    bounds = {
        "welch": b_welch,
        "orthoplex": b_orth,
        "levenshtein2": b_lev2,
        "bukh_cox": b_bc,
        "hamming_ball": b_ham,
    }
    best_name = max(bounds, key=lambda k: bounds[k])
    return {
        "bounds": bounds,
        "best_analytic_name": best_name,
        "best_analytic": bounds[best_name],
    }


# ============================================================================
# Exact BigInt P61 Verifier (Zero-Drift Parity with MinMax Arena Server)
# ============================================================================


def parse_exact(val: Any) -> Fraction:
    """Parse a decimal or rational string into an exact Fraction."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    s = str(val).strip()
    if "/" in s:
        num, den = s.split("/", 1)
        return Fraction(int(num.strip()), int(den.strip()))
    return Fraction(Decimal(s))


def check_decimal_grid(val: Any, max_places: int = 9) -> tuple[bool, str]:
    """Verify value is a plain decimal string with at most max_places fractional digits."""
    s = str(val).strip()
    if "/" in s or "e" in s.lower():
        return False, f"non-decimal string: {s}"
    if "." in s:
        frac = s.split(".", 1)[1]
        if len(frac) > max_places:
            return False, f"too many decimal places ({len(frac)} > {max_places}): {s}"
    try:
        Decimal(s)
    except Exception as exc:
        return False, f"invalid decimal {s}: {exc}"
    return True, "ok"


def verify_p61(answer: dict[str, Any], d: int, n: int) -> tuple[bool, str, int | None, Fraction | None]:
    """Exact BigInt verifier for MinMax Arena P61 (9-decimal grid, [-1, 1] components).

    scoreStored = ceil(max_{i<j} |<z_i, z_j>|^2 / (||z_i||^2 ||z_j||^2) * 10^18).
    """
    vecs_raw = answer.get("vectors")
    if not isinstance(vecs_raw, list) or len(vecs_raw) != n:
        return False, f"expected {n} vectors", None, None
    S = 10**9
    Z: list[list[tuple[int, int]]] = []
    norms2: list[int] = []
    for idx, row in enumerate(vecs_raw):
        if not isinstance(row, list) or len(row) != d:
            return False, f"vector {idx} must have {d} complex pairs", None, None
        parsed_row: list[tuple[int, int]] = []
        n2 = 0
        for comp in row:
            if not isinstance(comp, list) or len(comp) != 2:
                return False, f"vector {idx} component must be [re, im]", None, None
            for val_s in comp:
                ok, msg = check_decimal_grid(val_s, 9)
                if not ok:
                    return False, f"vector {idx} grid: {msg}", None, None
                fv = parse_exact(val_s)
                if fv < -1 or fv > 1:
                    return False, f"vector {idx} component out of [-1, 1]", None, None
            re_i = int(parse_exact(comp[0]) * S)
            im_i = int(parse_exact(comp[1]) * S)
            parsed_row.append((re_i, im_i))
            n2 += re_i * re_i + im_i * im_i
        if n2 == 0:
            return False, f"vector {idx} is zero", None, None
        Z.append(parsed_row)
        norms2.append(n2)

    max_num, max_den = 0, 1
    for i in range(n):
        zi = Z[i]
        ni = norms2[i]
        for j in range(i + 1, n):
            zj = Z[j]
            dot_re = 0
            dot_im = 0
            for k in range(d):
                a, b = zi[k]
                c, e = zj[k]
                dot_re += a * c + b * e
                dot_im += a * e - b * c
            num = dot_re * dot_re + dot_im * dot_im
            den = ni * norms2[j]
            if num * max_den > max_num * den:
                max_num, max_den = num, den

    score_stored = (max_num * 10**18 + max_den - 1) // max_den
    return True, "ok", score_stored, Fraction(max_num, max_den)


def p61_answer_to_matrix(answer: dict[str, Any]) -> np.ndarray:
    """Convert P61 answer dict (`vectors` of shape n x d x 2) to normalized Z of shape (d, n)."""
    vecs = answer["vectors"]
    n = len(vecs)
    d = len(vecs[0])
    Z = np.zeros((d, n), dtype=np.complex128)
    for j, row in enumerate(vecs):
        for r, comp in enumerate(row):
            Z[r, j] = complex(float(comp[0]), float(comp[1]))
    return normalize_cols(Z)


# ============================================================================
# Game of Sloanes Canonical .txt / .m I/O
# ============================================================================


def load_gos_txt(path: Path, d: int, n: int) -> np.ndarray:
    """Parse a GameofSloanes .txt packing file (2*d*n lines: all d*n real col-major, then d*n imag col-major)."""
    raw_lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    vals = [float(x) for x in raw_lines]
    if len(vals) != 2 * d * n:
        raise ValueError(f"{path}: expected {2 * d * n} floats for (d={d}, n={n}), got {len(vals)}")
    half = d * n
    re = np.asarray(vals[:half], dtype=np.float64).reshape((d, n), order="F")
    im = np.asarray(vals[half:], dtype=np.float64).reshape((d, n), order="F")
    Z = re + 1j * im
    return normalize_cols(Z)


def save_gos_txt(path: Path, Z: np.ndarray, decimals: int = 16) -> None:
    """Write canonical GameofSloanes .txt file (LF-only, 2*d*n entries: real col-major, then imag col-major)."""
    Zu = normalize_cols(Z)
    d, n = Zu.shape
    re_flat = Zu.real.reshape(d * n, order="F")
    im_flat = Zu.imag.reshape(d * n, order="F")
    fmt = f"{{:.{decimals}f}}"
    lines = [fmt.format(float(x)) for x in re_flat] + [fmt.format(float(x)) for x in im_flat]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def save_gos_matlab(path: Path, Z: np.ndarray, var_name: str = "F", decimals: int = 16) -> None:
    """Write canonical MATLAB .m script constructing unit-norm synthesis matrix F (d x n)."""
    Zu = normalize_cols(Z)
    d, n = Zu.shape
    fmt = f"{{:.{decimals}f}}"
    rows_str: list[str] = []
    for r in range(d):
        entries = []
        for j in range(n):
            rv = float(Zu[r, j].real)
            iv = float(Zu[r, j].imag)
            sign = "+" if iv >= 0 else "-"
            entries.append(f"{fmt.format(rv)}{sign}{fmt.format(abs(iv))}i")
        rows_str.append("  " + ", ".join(entries))
    body = f"% Complex projective packing in CP^{{{d - 1}}} (d={d}, n={n})\n"
    body += f"{var_name} = [\n" + ";\n".join(rows_str) + "\n];\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8", newline="\n")


# ============================================================================
# Fail-Open Connectome Research Control Hooks & Local Ledger Fallback
# ============================================================================


def _load_rc_hooks() -> Any | None:
    if os.environ.get("CONNECTOME_DISABLE_LEDGER") == "1":
        return None
    try:
        return importlib.import_module("research_control.hooks")
    except Exception:
        return None


def connectome_preflight(target: str, method: str) -> dict[str, Any]:
    """Fail-open preflight check against Connectome research_control graveyard."""
    hooks = _load_rc_hooks()
    if hooks is not None and hasattr(hooks, "preflight_check"):
        try:
            res = hooks.preflight_check(target=target, method=method)
            return {"source": "research_control", "result": res}
        except Exception as exc:
            return {"source": "fallback", "warning": str(exc), "proceed": True}
    return {"source": "local_noop", "proceed": True}


def connectome_record_run(
    target: str,
    method: str,
    metrics: dict[str, Any],
    Z: np.ndarray | None = None,
    fallback_jsonl: Path | None = None,
) -> dict[str, Any]:
    """Fail-open ledger recording to research_control.hooks with deterministic local JSONL fallback."""
    entry: dict[str, Any] = {
        "target": target,
        "method": method,
        "metrics": metrics,
        "basin_hash": basin_hash(Z) if Z is not None else None,
    }
    hooks = _load_rc_hooks()
    recorded_rc = False
    if hooks is not None and hasattr(hooks, "record_run"):
        try:
            hooks.record_run(
                target=target,
                method=method,
                metrics=metrics,
                fingerprint=entry["basin_hash"],
            )
            recorded_rc = True
        except Exception:
            recorded_rc = False
    entry["recorded_rc"] = recorded_rc
    if fallback_jsonl is not None:
        fallback_jsonl.parent.mkdir(parents=True, exist_ok=True)
        with fallback_jsonl.open("a", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(entry, sort_keys=True) + "\n")
    return entry
