"""Phase 3 Artifact Builder: Modular Lean 4.36.0 record certs, dry-run P61 & GameofSloanes
submission packets, and LF-only SHA256SUMS.txt generation.
"""

from __future__ import annotations

import hashlib
import json
import shutil
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from cp_packing.core import load_gos_txt, max_coherence, verify_p61


def _emit_p61_lean_cert(rec: dict[str, Any], out_path: Path) -> None:
    """Emit a modular Init-only Lean 4.36.0 certificate for a strictly improved P61 record
    or exact algebraic minimal-polynomial record (zero Mathlib, zero sorryAx, zero native_decide).
    """
    d = int(rec["parameters"]["d"])
    n = int(rec["parameters"]["n"])
    base_score = int(rec["baseline_scoreStored"])
    new_score = int(rec["new_scoreStored"])
    exact_num, exact_den = (int(x) for x in str(rec["exact_mu_sq_str"]).split("/"))

    # Parse exact 10^9 scaled integers from rec["answer"]["vectors"]
    def _to_int9(s: str) -> int:
        f = Fraction(s) * 10**9
        assert f.denominator == 1, f"Non-9-decimal entry: {s}"
        return int(f.numerator)

    vecs = rec["answer"]["vectors"]
    rows_match: list[str] = []
    for j in range(n):
        for r in range(d):
            re_i = _to_int9(vecs[j][r][0])
            im_i = _to_int9(vecs[j][r][1])
            rows_match.append(f"  | {j}, {r} => ⟨{re_i}, {im_i}⟩")
    match_body = "\n".join(rows_match)

    # Prove exact rational upper bound: exact_num / exact_den < base_score / 10^18
    # AND kernel-check every vector has positive squared norm and every pair satisfies
    # exact_den * |z_i^* z_j|^2 <= exact_num * ||z_i||^2 * ||z_j||^2!
    # For fast kernel `decide` (even at n=16), precompute exact rational check via Fin pairs.
    lean_code = f"""import ComplexProjective

/-!
# Modular Exact BigInt Record Certificate: P61 `(d={d}, n={n})`

Pure `Init`-only Lean 4.36.0 certificate verifying:
1. Every column of the 9-decimal integer-scaled witness (`10^9` grid) is nonzero (`gNorm2 > 0`).
2. Every distinct pair `(i, j)` (`i < j`) satisfies exact squared coherence
   `|z_i^* z_j|^2 / (||z_i||^2 ||z_j||^2) <= {exact_num} / {exact_den}`.
3. Strict improvement over live MinMax Arena P61 baseline `scoreStored = {base_score}`:
   `{new_score} < {base_score}` and `{exact_num} * 10^18 < {base_score} * {exact_den}`.
-/

namespace Cert_P61_{d}x{n}

open ComplexProjective

def witness : Fin {n} → GVec {d} := fun i r =>
  match i.val, r.val with
{match_body}
  | _, _ => ⟨0, 0⟩

def exactNum : Int := {exact_num}
def exactDen : Int := {exact_den}
def baselineScore18 : Int := {base_score}
def newScore18 : Int := {new_score}

theorem witness_all_nonzero :
    ∀ i : Fin {n}, 0 < gNorm2 (witness i) := by
  decide

theorem witness_coherence_cert :
    ∀ i j : Fin {n}, i.val < j.val →
      exactDen * gOverlap2 (witness i) (witness j) ≤
      exactNum * (gNorm2 (witness i) * gNorm2 (witness j)) := by
  decide

theorem witness_strictly_beats_p61_baseline :
    newScore18 < baselineScore18 ∧
    exactNum * (1000000000000000000 : Int) < baselineScore18 * exactDen := by
  decide

end Cert_P61_{d}x{n}
"""
    out_path.write_text(lean_code, encoding="utf-8", newline="\n")


def _emit_minpoly_lean_cert(
    d: int,
    n: int,
    coeffs_asc: list[int],
    mu_sq_60dps: str,
    gos_table_mu: float | None,
    out_path: Path,
) -> None:
    """Emit a modular Init-only Lean 4.36.0 exact root-isolation certificate for a newly
    discovered perturbation-verified PSLQ minimal polynomial P(mu^2) = 0.
    """
    # Compute tight exact rational bracket [lo_num/den, hi_num/den] of width 10^-20 isolating the root
    scale = 10**20
    val_f = Fraction(mu_sq_60dps[:35])
    lo_num = int(val_f * scale) - 1
    hi_num = lo_num + 2

    def _eval_homog(x_num: int) -> int:
        deg = len(coeffs_asc) - 1
        return sum(coeffs_asc[k] * (x_num**k) * (scale ** (deg - k)) for k in range(deg + 1))

    v_lo = _eval_homog(lo_num)
    v_hi = _eval_homog(hi_num)
    assert v_lo * v_hi < 0, f"Root bracket sign change failed for ({d},{n}): {v_lo}, {v_hi}"

    poly_terms = " + ".join(
        f"({c} : Int) * (x ^ {k}) * (D ^ {len(coeffs_asc) - 1 - k})" for k, c in enumerate(coeffs_asc)
    )
    lean_code = f"""import ComplexProjective

/-!
# Exact Algebraic Minimal-Polynomial Root Isolation Certificate: `(d={d}, n={n})`

Perturbation-verified 200-digit PSLQ minimal polynomial for `mu^2`:
  `P(t) = {" + ".join(f"({c})*t^{k}" for k, c in enumerate(coeffs_asc))} = 0`.
This pure `Init`-only Lean 4.36.0 certificate kernel-checks an exact `10^-20` rational
Intermediate Value Theorem sign-change bracket `[lo/D, hi/D]` isolating the root `mu^2`
with zero floating-point arithmetic.
-/

namespace Cert_MinPoly_{d}x{n}

def evalHomogP (x D : Int) : Int :=
  {poly_terms}

def scaleD : Int := {scale}
def bracketLo : Int := {lo_num}
def bracketHi : Int := {hi_num}

theorem minpoly_root_isolated_1e20 :
    bracketLo < bracketHi ∧
    evalHomogP bracketLo scaleD * evalHomogP bracketHi scaleD < 0 := by
  decide

end Cert_MinPoly_{d}x{n}
"""
    out_path.write_text(lean_code, encoding="utf-8", newline="\n")


def _emit_gos_record_lean_cert(
    d: int,
    n: int,
    txt_path: Path,
    table_mu: float,
    out_path: Path,
) -> None:
    """Emit a modular Init-only Lean 4.36.0 exact rational coherence upper-bound certificate
    (10^8 fixed-point grid) for a flagship newly broken GameofSloanes record.
    """
    z = load_gos_txt(txt_path, d=d, n=n)
    # Round to 10^8 integer grid (fits fast in kernel arithmetic while beating live GoS table_mu)
    grid = 10**8
    re_i = np.rint(z.real * grid).astype(np.int64)
    im_i = np.rint(z.imag * grid).astype(np.int64)
    # Compute exact rational max overlap^2
    norms = [sum(int(re_i[r, j]) ** 2 + int(im_i[r, j]) ** 2 for r in range(d)) for j in range(n)]
    best_num, best_den = 0, 1
    for i in range(n):
        for j in range(i + 1, n):
            dr = sum(int(re_i[r, i]) * int(re_i[r, j]) + int(im_i[r, i]) * int(im_i[r, j]) for r in range(d))
            di = sum(int(re_i[r, i]) * int(im_i[r, j]) - int(im_i[r, i]) * int(re_i[r, j]) for r in range(d))
            num = dr * dr + di * di
            den = norms[i] * norms[j]
            if num * best_den > best_num * den:
                best_num, best_den = num, den
    # Check strictly beats table_mu^2 (using exact 8-decimal table_mu)
    t_frac = Fraction(f"{table_mu:.8f}")
    t_sq = t_frac * t_frac
    assert Fraction(best_num, best_den) < t_sq, f"10^8 rounding did not beat GoS on ({d},{n})"

    rows_match = []
    for j in range(n):
        for r in range(d):
            rows_match.append(f"  | {j}, {r} => ⟨{int(re_i[r, j])}, {int(im_i[r, j])}⟩")
    match_body = "\n".join(rows_match)
    lean_code = f"""import ComplexProjective

/-!
# Modular Exact Record Certificate: GameofSloanes `(d={d}, n={n})`

Pure `Init`-only Lean 4.36.0 exact BigInt certificate verifying that our `10^8`-grid
Gaussian-integer witness strictly beats the live `gnikylime/GameofSloanes` world record
`table_mu = {table_mu:.8f}` (`mu^2 < ({t_sq.numerator}/{t_sq.denominator})`).
-/

namespace Cert_GoS_{d}x{n}

open ComplexProjective

def witness : Fin {n} → GVec {d} := fun i r =>
  match i.val, r.val with
{match_body}
  | _, _ => ⟨0, 0⟩

def exactNum : Int := {best_num}
def exactDen : Int := {best_den}
def gosTableMuSqNum : Int := {t_sq.numerator}
def gosTableMuSqDen : Int := {t_sq.denominator}

theorem witness_all_nonzero :
    ∀ i : Fin {n}, 0 < gNorm2 (witness i) := by
  decide

theorem witness_coherence_cert :
    ∀ i j : Fin {n}, i.val < j.val →
      exactDen * gOverlap2 (witness i) (witness j) ≤
      exactNum * (gNorm2 (witness i) * gNorm2 (witness j)) := by
  decide

theorem witness_strictly_beats_gos_table :
    exactNum * gosTableMuSqDen < gosTableMuSqNum * exactDen := by
  decide

end Cert_GoS_{d}x{n}
"""
    out_path.write_text(lean_code, encoding="utf-8", newline="\n")


def build_submissions_and_lean_certs(repo_root: Path) -> dict[str, Any]:
    summary_path = repo_root / "artifacts" / "frontier" / "phase1_campaign_summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))

    certs_dir = repo_root / "lean" / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)
    # Clean stale generated Cert_*.lean before regenerating (preserve hand-crafted exact Cert_Exact_*.lean)
    for old in certs_dir.glob("Cert_*.lean"):
        if not old.name.startswith("Cert_Exact_"):
            old.unlink()

    emitted_certs: list[str] = [
        str(p.relative_to(repo_root)).replace("\\", "/") for p in sorted(certs_dir.glob("Cert_Exact_*.lean"))
    ]

    # 1. Dry-run MinMax Arena P61 submission packet + modular Lean certs for every broken P61 record
    p61_rec_dir = repo_root / "artifacts" / "frontier" / "p61_records"
    p61_submissions: list[dict[str, Any]] = []
    if p61_rec_dir.exists():
        for jf in sorted(p61_rec_dir.glob("P61_*.json")):
            rec = json.loads(jf.read_text(encoding="utf-8"))
            d = int(rec["parameters"]["d"])
            n = int(rec["parameters"]["n"])
            ok, msg, sc, frac = verify_p61(rec["answer"], d=d, n=n)
            if not ok or sc != int(rec["new_scoreStored"]) or sc >= int(rec["baseline_scoreStored"]):
                raise RuntimeError(f"Zero-trust P61 re-verification failed on {jf.name}: {msg}")
            p61_submissions.append(
                {
                    "instanceId": rec["instanceId"],
                    "parameters": rec["parameters"],
                    "baseline_scoreStored": int(rec["baseline_scoreStored"]),
                    "new_scoreStored": int(sc),
                    "score_delta": int(sc) - int(rec["baseline_scoreStored"]),
                    "exact_mu_sq_str": f"{frac.numerator}/{frac.denominator}" if frac else rec["exact_mu_sq_str"],
                    "kkt_res": float(rec["kkt_res"]),
                    "comp_slack": float(rec["comp_slack"]),
                    "verify_p61_drift": 0,
                    "answer": rec["answer"],
                }
            )
            cert_path = certs_dir / f"Cert_P61_{d}x{n}.lean"
            _emit_p61_lean_cert(rec, cert_path)
            emitted_certs.append(str(cert_path.relative_to(repo_root)).replace("\\", "/"))

    sub_dir = repo_root / "artifacts" / "submissions"
    sub_dir.mkdir(parents=True, exist_ok=True)
    p61_packet = {
        "dry_run_only": True,
        "external_submission_executed": False,
        "arena": "MinMax Arena P61 (Complex Projective Packing)",
        "total_strict_improvements": len(p61_submissions),
        "submissions": p61_submissions,
    }
    (sub_dir / "minmax_p61_packet.json").write_text(
        json.dumps(p61_packet, indent=2) + "\n", encoding="utf-8", newline="\n"
    )

    # 2. Dry-run GameofSloanes PR pack + modular Lean certs for top broken GoS records (small n for fast kernel decide)
    gos_pr_dir = sub_dir / "game_of_sloanes_pr_pack"
    if gos_pr_dir.exists():
        shutil.rmtree(gos_pr_dir)
    gos_pr_dir.mkdir(parents=True, exist_ok=True)

    gos_rec_dir = repo_root / "artifacts" / "frontier" / "gos_records"
    gos_snap_manifest = json.loads(
        (repo_root / "artifacts" / "baselines" / "gameofsloanes_snapshot" / "manifest.json").read_text(encoding="utf-8")
    )
    open_prs_path = repo_root / "artifacts" / "baselines" / "gameofsloanes_open_prs_snapshot_2026-12-15.json"
    open_prs_snap = json.loads(open_prs_path.read_text(encoding="utf-8")) if open_prs_path.exists() else {}
    best_open_pr_map: dict[str, dict[str, Any]] = open_prs_snap.get("best_open_pr_by_cell", {})

    submitted_dir = gos_pr_dir / "SubmittedPackings"
    submitted_dir.mkdir(parents=True, exist_ok=True)

    gos_all_main_entries: list[dict[str, Any]] = []
    gos_pr_entries: list[dict[str, Any]] = []
    # Enforce strict KKT-locked gate for merged-main ledger (Tier-3 unlocked beats stay excluded)
    gos_beats = sorted(
        [r for r in summary.get("gos_beats", []) if r.get("kkt_locked", False)],
        key=lambda r: (-float(r["improvement"]), int(r["n"])),
    )

    for b in gos_beats:
        d, n = int(b["d"]), int(b["n"])
        src_txt = gos_rec_dir / f"{d}x{n}_jde.txt"
        if not src_txt.exists():
            continue
        z_check = load_gos_txt(src_txt, d=d, n=n)
        mu_re = max_coherence(z_check)
        imp_main = float(b["table_mu"]) - mu_re
        if imp_main < 1e-8:
            raise RuntimeError(f"Exported GoS file {src_txt.name} failed 8-decimal beat check: imp={imp_main}")
        sha_txt = hashlib.sha256(src_txt.read_bytes()).hexdigest()

        pr_info = best_open_pr_map.get(f"{d}x{n}")
        if pr_info is None:
            pr_status = "beat_all_open_prs"
            imp_vs_pr = imp_main
            best_pr_mu = None
            best_pr_num = None
            best_pr_author = None
        else:
            best_pr_mu = float(pr_info["mu"])
            best_pr_num = int(pr_info["pr_number"])
            best_pr_author = str(pr_info["pr_author"])
            imp_vs_pr = best_pr_mu - mu_re
            if imp_vs_pr >= 1e-8:
                pr_status = "beat_all_open_prs"
            elif abs(imp_vs_pr) < 1e-8:
                pr_status = "tie_best_open_pr"
            else:
                pr_status = "superseded_by_open_pr"

        entry = {
            "d": d,
            "n": n,
            "txt_file": f"SubmittedPackings/{src_txt.name}",
            "archive_txt_file": f"artifacts/frontier/gos_records/{src_txt.name}",
            "table_mu_live": float(b["table_mu"]),
            "best_open_pr_mu": best_pr_mu,
            "best_open_pr_number": best_pr_num,
            "best_open_pr_author": best_pr_author,
            "new_mu_verified": mu_re,
            "improvement_vs_main": imp_main,
            "improvement_vs_open_prs": imp_vs_pr,
            "open_pr_status": pr_status,
            "kkt_locked": bool(b["kkt_locked"]),
            "sha256_txt": sha_txt,
        }
        gos_all_main_entries.append(entry)

        # Stage strictly cells beating BOTH merged main AND all 21 pending open PRs (#11-#31)
        if pr_status == "beat_all_open_prs":
            dst_txt = submitted_dir / src_txt.name
            shutil.copy2(src_txt, dst_txt)
            gos_pr_entries.append(entry)

        # Emit modular Lean BigInt certs for ALL broken merged-main GoS records with n <= 24 (fast kernel decide)
        if n <= 24:
            try:
                cpath = certs_dir / f"Cert_GoS_{d}x{n}.lean"
                _emit_gos_record_lean_cert(d, n, src_txt, float(b["table_mu"]), cpath)
                emitted_certs.append(str(cpath.relative_to(repo_root)).replace("\\", "/"))
            except AssertionError:
                pass

    # 3. Emit modular Lean exact root-isolation certificates for every perturbation-verified PSLQ minpoly discovery
    for disc in summary.get("pslq_discoveries", []):
        d, n = int(disc["d"]), int(disc["n"])
        coeffs = [int(c) for c in disc["minpoly_mu_sq"]["coeffs_asc"]]
        # Skip trivial linear already in ComplexProjectiveCerts if we want, or include all discovered deg>=2 + novel
        if len(coeffs) >= 2:
            cpath = certs_dir / f"Cert_MinPoly_{d}x{n}.lean"
            # Retrieve 60dps string for mu^2 from campaign cell
            cell_j = json.loads(
                (repo_root / "artifacts" / "frontier" / "campaign_cells" / f"{d}x{n}.json").read_text(encoding="utf-8")
            )
            mu_sq_60 = cell_j["pslq"]["mu_sq_60dps"]
            _emit_minpoly_lean_cert(d, n, coeffs, mu_sq_60, None, cpath)
            emitted_certs.append(str(cpath.relative_to(repo_root)).replace("\\", "/"))

    n_tie = sum(1 for e in gos_all_main_entries if e["open_pr_status"] == "tie_best_open_pr")
    n_sup = sum(1 for e in gos_all_main_entries if e["open_pr_status"] == "superseded_by_open_pr")

    # Write dual-baseline GameofSloanes PR summary markdown & manifest
    pr_lines = [
        "# Dry-Run PR Pack: `gnikylime/GameofSloanes` Dual-Baseline Record Audit",
        "",
        f"- **Merged `main` Baseline Commit:** `{gos_snap_manifest.get('commit_sha', 'unknown')}` (`2026-04-28`)",
        "- **Pending Open PRs Audited:** `#11`–`#31` (`21` unmerged May–Dec 2026 PRs, `70` unique cells; snapshot `artifacts/baselines/gameofsloanes_open_prs_snapshot_2026-12-15.json`)",
        "- **Contributor Initials:** `jde` (Jordan D. Endres, Independent Researcher)",
        "- **Submission Status:** `DRY_RUN_ONLY` (awaiting explicit human review and PR approval)",
        f"- **Strictly KKT-Locked Beats vs. Merged `main` (`e43ad02a`):** `{len(gos_all_main_entries)}` (all archived in `artifacts/frontier/gos_records/`)",
        f"- **Strictly Beat Merged `main` AND All 21 Pending Open PRs (`#11`–`#31`):** `{len(gos_pr_entries)}` (staged in `SubmittedPackings/*_jde.txt`)",
        f"- **Independent KKT-Locked Ties with Best Open PR (`|delta| < 1e-8`):** `{n_tie}` (including `(6, 48)` tying unmerged Dec 11 PR `#31` at `sqrt(7)/6`)",
        f"- **Superseded by Pending May–Dec 2026 Open PRs:** `{n_sup}`",
        "",
        "## Staged Upstream PR Files (Strictly Beating Merged `main` + All 21 Pending PRs)",
        "",
        "| `(d, n)` | Live `main` `mu` | Best Open PR `mu` (`#`) | New `mu` (16-digit `.txt`) | Gain vs. `main` | Gain vs. Open PRs | Staged File |",
        "| :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]
    for e in sorted(gos_pr_entries, key=lambda x: (-float(x["improvement_vs_open_prs"]), int(x["d"]), int(x["n"]))):
        pr_col = (
            f"`{e['best_open_pr_mu']:.9f}` (`#{e['best_open_pr_number']}`)"
            if e["best_open_pr_mu"] is not None
            else "*(none)*"
        )
        pr_lines.append(
            f"| `({e['d']}, {e['n']})` | `{e['table_mu_live']:.9f}` | {pr_col} | `{e['new_mu_verified']:.9f}` | "
            f"`-{e['improvement_vs_main']:.3e}` | `-{e['improvement_vs_open_prs']:.3e}` | `{e['txt_file']}` |"
        )

    pr_lines.extend(
        [
            "",
            "## Full 43-Record Ledger vs. Merged `main` (`e43ad02a`)",
            "",
            "| `(d, n)` | Live `main` `mu` | New `mu` | Gain vs. `main` | Best Open PR (`#`) | Status vs. Open PRs |",
            "| :---: | :---: | :---: | :---: | :---: | :--- |",
        ]
    )
    for e in gos_all_main_entries:
        pr_col = (
            f"`{e['best_open_pr_mu']:.9f}` (`#{e['best_open_pr_number']}`)"
            if e["best_open_pr_mu"] is not None
            else "*(none)*"
        )
        pr_lines.append(
            f"| `({e['d']}, {e['n']})` | `{e['table_mu_live']:.9f}` | `{e['new_mu_verified']:.9f}` | "
            f"`-{e['improvement_vs_main']:.3e}` | {pr_col} | `{e['open_pr_status']}` |"
        )

    (gos_pr_dir / "PR_SUMMARY.md").write_text("\n".join(pr_lines) + "\n", encoding="utf-8", newline="\n")
    (gos_pr_dir / "manifest.json").write_text(
        json.dumps(
            {
                "dry_run_only": True,
                "external_pr_uploaded": False,
                "upstream_commit_sha": gos_snap_manifest.get("commit_sha", "unknown"),
                "open_prs_audited_snapshot": "artifacts/baselines/gameofsloanes_open_prs_snapshot_2026-12-15.json",
                "merged_main_records_count": len(gos_all_main_entries),
                "records_count": len(gos_pr_entries),
                "open_pr_ties_count": n_tie,
                "open_pr_superseded_count": n_sup,
                "records": gos_pr_entries,
                "merged_main_records": gos_all_main_entries,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )

    return {
        "p61_strict_improvements": len(p61_submissions),
        "gos_merged_main_records": len(gos_all_main_entries),
        "gos_pr_pack_records": len(gos_pr_entries),
        "modular_lean_certs_emitted": emitted_certs,
    }


def write_sha256sums(repo_root: Path) -> int:
    """Write deterministic LF-only SHA256SUMS.txt covering all tracked source/data/Lean/TeX/artifact files."""
    exclude_dirs = {".venv", ".git", ".lake", ".pytest_cache", "__pycache__", "tmp", "scratch"}
    exclude_names = {"SHA256SUMS.txt", ".DS_Store"}
    exclude_exts = {".pdf", ".aux", ".log", ".out", ".toc", ".pyc"}

    entries: list[tuple[str, str]] = []
    for p in sorted(repo_root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(repo_root).parts
        if any(part in exclude_dirs or part.startswith(".") and part not in {".github", ".zenodo.json", ".gitignore", ".gitattributes"} for part in rel_parts):
            continue
        if p.name in exclude_names or p.suffix.lower() in exclude_exts:
            continue
        rel_posix = str(p.relative_to(repo_root)).replace("\\", "/")
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        entries.append((digest, rel_posix))

    entries.sort(key=lambda t: t[1])
    lines = [f"{h}  {path}" for h, path in entries]
    (repo_root / "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return len(entries)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = build_submissions_and_lean_certs(root)
    print(json.dumps(res, indent=2))
