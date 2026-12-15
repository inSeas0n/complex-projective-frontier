"""Stage 0 Dual-Arena Baseline Snapshot, Parser Self-Checks, Tightness Audit & Headroom Radar.

Ingests:
  1. MinMax Arena P61 (25 exact 9-decimal BigInt cells, d=3..6, n<=16).
  2. gnikylime/GameofSloanes canonical leaderboard & .txt packings (d=2..7, d+2<=n<=49 + sporadic (8,64)).
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import shutil
from pathlib import Path
from typing import Any

import numpy as np

from cp_packing.core import (
    analytic_lower_bounds,
    bargmann_3cycles,
    basin_hash,
    load_gos_txt,
    max_coherence,
    p61_answer_to_matrix,
    tightness_metrics,
    verify_p61,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
BASELINES_DIR = REPO_ROOT / "artifacts" / "baselines"
GOS_SNAPSHOT_DIR = BASELINES_DIR / "gameofsloanes_snapshot"
P61_SNAPSHOT_PATH = BASELINES_DIR / "P61_snapshot.json"

_ROW_RE = re.compile(
    r"<tr>\s*<td>(\d+)</td>\s*<td>(\d+)</td>\s*<td>([^<]+)</td>\s*<td>([^<]+)</td>\s*"
    r"<td>([^<]*)</td>\s*<td><a href=\"([^\"]+)\">File</a></td>\s*<td>(.*?)</td>\s*</tr>",
    re.DOTALL,
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_gos_readme_table(readme_text: str) -> list[dict[str, Any]]:
    """Parse HTML leaderboard rows from GameofSloanes README.md."""
    rows: list[dict[str, Any]] = []
    for m in _ROW_RE.finditer(readme_text):
        d = int(m.group(1))
        n = int(m.group(2))
        best_mu = float(m.group(3).strip())
        lb_mu = float(m.group(4).strip())
        creator = m.group(5).strip()
        rel_href = m.group(6).strip()
        notes = m.group(7).strip()
        provably_opt = ("&#9675;" in notes) or ("○" in notes)
        conj_opt = ("&#9651;" in notes) or ("△" in notes)
        rows.append(
            {
                "d": d,
                "n": n,
                "table_mu": best_mu,
                "table_lb": lb_mu,
                "creator": creator,
                "rel_path": rel_href,
                "notes": notes,
                "provably_optimal": provably_opt,
                "conjectured_optimal": conj_opt,
            }
        )
    return rows


def snapshot_gameofsloanes(
    clone_dir: Path,
    commit_sha: str,
    commit_date: str,
    dst_dir: Path = GOS_SNAPSHOT_DIR,
) -> dict[str, Any]:
    """Copy pinned GameofSloanes README + d=2..7, n<=49 (+ sporadic 8x64) packings into snapshot dir."""
    dst_dir.mkdir(parents=True, exist_ok=True)
    packings_dst = dst_dir / "CurrentBestPackings"
    packings_dst.mkdir(parents=True, exist_ok=True)

    readme_src = clone_dir / "README.md"
    readme_dst = dst_dir / "README.md"
    readme_dst.write_text(
        readme_src.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n"),
        encoding="utf-8",
        newline="\n",
    )

    rows = parse_gos_readme_table(readme_dst.read_text(encoding="utf-8"))
    target_rows = [
        r for r in rows if (2 <= r["d"] <= 7 and r["d"] + 2 <= r["n"] <= 49) or (r["d"] == 8 and r["n"] == 64)
    ]

    file_hashes: dict[str, str] = {"README.md": sha256_file(readme_dst)}
    copied_entries: list[dict[str, Any]] = []

    for r in target_rows:
        src_fp = clone_dir / r["rel_path"]
        if not src_fp.exists():
            raise FileNotFoundError(f"Missing GameofSloanes packing file: {src_fp}")
        dst_fp = dst_dir / r["rel_path"]
        dst_fp.parent.mkdir(parents=True, exist_ok=True)
        # Normalize to LF while preserving exact decimal text
        txt = src_fp.read_text(encoding="utf-8").replace("\r\n", "\n").replace("\r", "\n")
        dst_fp.write_text(txt, encoding="utf-8", newline="\n")
        h = sha256_file(dst_fp)
        file_hashes[r["rel_path"]] = h
        copied_entries.append({**r, "sha256": h})

    # Copy MatlabTools format references for PR schema verification
    matlab_src = clone_dir / "MatlabTools"
    if matlab_src.exists():
        matlab_dst = dst_dir / "MatlabTools"
        matlab_dst.mkdir(parents=True, exist_ok=True)
        for fn in ("convertToMat.m", "saveText.m", "MatlabReadMe.txt"):
            sp = matlab_src / fn
            if sp.exists():
                dp = matlab_dst / fn
                dp.write_text(
                    sp.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n"),
                    encoding="utf-8",
                    newline="\n",
                )
                file_hashes[f"MatlabTools/{fn}"] = sha256_file(dp)

    manifest = {
        "repo": "https://github.com/gnikylime/GameofSloanes",
        "commit_sha": commit_sha,
        "commit_date": commit_date,
        "format_contract": {
            "layout": "2*d*n newline-separated floats: all d*n real parts column-major, then d*n imag parts column-major",
            "filename_pattern": "{d}x{n}_{init}.txt (3-4 alpha chars for init)",
            "improvement_threshold": "beats previous Best Coherence in at least the 8th decimal place (< table_mu - 5e-9)",
            "unit_metric": "coherence mu = max_{i<j} |z_i^* z_j| (not chordal distance)",
        },
        "total_cells_snapshotted": len(copied_entries),
        "file_hashes": file_hashes,
        "entries": copied_entries,
    }
    manifest_path = dst_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    return manifest


def run_gos_parser_self_checks(snapshot_dir: Path = GOS_SNAPSHOT_DIR) -> dict[str, Any]:
    """Mandatory parser self-checks: (3,9)->0.5, (4,16)->1/sqrt(5), (3,12)->1/sqrt(3), (8,64)->1/3."""
    manifest = json.loads((snapshot_dir / "manifest.json").read_text(encoding="utf-8"))
    by_dn = {(e["d"], e["n"]): e for e in manifest["entries"]}
    checks = [
        ((3, 9), 0.5, "Hesse SIC-POVM"),
        ((4, 16), 1.0 / math.sqrt(5.0), "Zauner SIC-POVM"),
        ((3, 12), 1.0 / math.sqrt(3.0), "Maximal MUB d=3"),
        ((8, 64), 1.0 / 3.0, "Hoggar-64 SIC-POVM"),
    ]
    results = []
    for (d, n), expected, label in checks:
        e = by_dn[(d, n)]
        Z = load_gos_txt(snapshot_dir / e["rel_path"], d, n)
        mu = max_coherence(Z)
        err = abs(mu - expected)
        if err > 1e-6:
            raise AssertionError(f"Parser self-check failed for {label} ({d},{n}): got {mu}, expected {expected}")
        results.append(
            {
                "label": label,
                "d": d,
                "n": n,
                "parsed_mu": mu,
                "expected_mu": expected,
                "abs_err": err,
                "table_mu": e["table_mu"],
            }
        )
    return {"passed": True, "checks": results}


def audit_p61_baselines(p61_path: Path = P61_SNAPSHOT_PATH) -> dict[str, Any]:
    """Audit all 25 P61 baseline witnesses: 0-drift verify_p61, tightness eigenvalues, Bargmann 3-cycles."""
    raw = json.loads(p61_path.read_text(encoding="utf-8"))
    instances = raw if isinstance(raw, list) else raw.get("instances", [])
    if len(instances) != 25:
        raise ValueError(f"Expected 25 P61 instances, found {len(instances)}")

    audited: list[dict[str, Any]] = []
    tight_count = 0
    complex_count = 0

    for inst in sorted(instances, key=lambda x: (int(x["parameters"]["d"]), int(x["parameters"]["n"]))):
        iid = inst["instanceId"]
        d = int(inst["parameters"]["d"])
        n = int(inst["parameters"]["n"])
        stored_live = int(inst["scoreStored"])
        ok, msg, computed_stored, exact_frac = verify_p61(inst["answer"], d, n)
        if not ok or computed_stored is None or exact_frac is None:
            raise AssertionError(f"P61 baseline {iid} failed verify_p61: {msg}")
        drift = computed_stored - stored_live
        if drift != 0:
            raise AssertionError(f"P61 baseline {iid} non-zero drift: computed={computed_stored}, live={stored_live}")

        Z = p61_answer_to_matrix(inst["answer"])
        mu_fp64 = max_coherence(Z)
        mu_exact = math.sqrt(float(exact_frac))
        t_info = tightness_metrics(Z)
        b_info = bargmann_3cycles(Z)
        if t_info["is_tight"]:
            tight_count += 1
        if b_info["is_genuinely_complex"]:
            complex_count += 1

        # Active pairs within 1e-4 of mu
        G = Z.conj().T @ Z
        absG = np.abs(G)
        iu, ju = np.triu_indices(n, k=1)
        active_pairs = int(np.sum(absG[iu, ju] >= mu_fp64 - 1e-4))
        total_pairs = n * (n - 1) // 2

        lb_info = analytic_lower_bounds(d, n)
        kb = inst.get("knownBest") or {}
        kb_low = float((kb.get("range") or {}).get("lower", kb.get("display", "1.0")))

        audited.append(
            {
                "instanceId": iid,
                "d": d,
                "n": n,
                "scoreStored": stored_live,
                "drift": drift,
                "mu_exact": mu_exact,
                "mu_fp64": mu_fp64,
                "knownBest_lower": kb_low,
                "recordStatus": inst.get("recordStatus", ""),
                "holder": inst.get("holder", ""),
                "active_pairs": active_pairs,
                "total_pairs": total_pairs,
                "tightness": t_info,
                "bargmann": {
                    "max_abs_im_all": b_info["max_abs_im_all"],
                    "max_abs_im_active": b_info["max_abs_im_active"],
                    "active_triangle_count": b_info["active_triangle_count"],
                    "is_genuinely_complex": b_info["is_genuinely_complex"],
                },
                "analytic_bounds": lb_info,
                "basin_hash": basin_hash(Z),
            }
        )

    return {
        "snapshot_sha256": sha256_file(p61_path),
        "total_cells": len(audited),
        "zero_drift_all": all(x["drift"] == 0 for x in audited),
        "tight_count": tight_count,
        "non_tight_count": len(audited) - tight_count,
        "genuinely_complex_count": complex_count,
        "cells": audited,
    }


def audit_gos_baselines(
    snapshot_dir: Path = GOS_SNAPSHOT_DIR,
    delsarte_bounds: dict[tuple[int, int], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Audit all snapshotted GameofSloanes packings and compute headroom radar."""
    self_checks = run_gos_parser_self_checks(snapshot_dir)
    manifest = json.loads((snapshot_dir / "manifest.json").read_text(encoding="utf-8"))

    audited: list[dict[str, Any]] = []
    max_table_drift = 0.0
    for e in manifest["entries"]:
        d, n = int(e["d"]), int(e["n"])
        Z = load_gos_txt(snapshot_dir / e["rel_path"], d, n)
        mu_parsed = max_coherence(Z)
        table_drift = abs(mu_parsed - float(e["table_mu"]))
        if table_drift > max_table_drift:
            max_table_drift = table_drift
        t_info = tightness_metrics(Z)
        lb_info = analytic_lower_bounds(d, n)
        best_lb = lb_info["best_analytic"]
        best_lb_name = lb_info["best_analytic_name"]

        delsarte_mu = None
        delsarte_deg = None
        if delsarte_bounds and (d, n) in delsarte_bounds:
            db = delsarte_bounds[(d, n)]
            delsarte_mu = float(db["mu_lb"])
            delsarte_deg = int(db["degree"])
            if delsarte_mu > best_lb:
                best_lb = delsarte_mu
                best_lb_name = f"delsarte_deg{delsarte_deg}"

        # Also respect GoS table_lb as lower bound reference (never lower than our verified analytic/Delsarte)
        eff_lb = max(best_lb, float(e["table_lb"]))
        headroom_abs = max(0.0, mu_parsed - eff_lb)
        headroom_rel = headroom_abs / max(eff_lb, 1e-12)

        audited.append(
            {
                "d": d,
                "n": n,
                "creator": e["creator"],
                "rel_path": e["rel_path"],
                "table_mu": float(e["table_mu"]),
                "parsed_mu": mu_parsed,
                "table_drift": table_drift,
                "table_lb": float(e["table_lb"]),
                "analytic_lb": lb_info["best_analytic"],
                "analytic_lb_name": lb_info["best_analytic_name"],
                "delsarte_lb": delsarte_mu,
                "delsarte_deg": delsarte_deg,
                "effective_lb": eff_lb,
                "effective_lb_name": best_lb_name if best_lb >= float(e["table_lb"]) - 1e-7 else "gos_table_lb",
                "headroom_abs": headroom_abs,
                "headroom_rel": headroom_rel,
                "provably_optimal": bool(e["provably_optimal"]),
                "conjectured_optimal": bool(e["conjectured_optimal"]),
                "is_tight": t_info["is_tight"],
                "rel_eig_spread": t_info["rel_spread"],
                "basin_hash": basin_hash(Z),
            }
        )

    # Rank Top-60 highest-headroom open cells (d in {3..7}, n <= 49, not provably optimal; d=2 only if strictly open)
    open_d3_7 = [
        c
        for c in audited
        if 3 <= c["d"] <= 7
        and c["n"] <= 49
        and not c["provably_optimal"]
        and c["headroom_abs"] > 1e-7
    ]
    open_d3_7.sort(key=lambda c: (-c["headroom_rel"], -c["headroom_abs"], c["d"], c["n"]))
    top60 = open_d3_7[:60]

    # Check d=2 disposition (reference Tammes S^2 table; note open non-provably-optimal cells separately)
    d2_cells = [c for c in audited if c["d"] == 2]
    d2_open = [c for c in d2_cells if not c["provably_optimal"] and c["headroom_abs"] > 1e-7]

    return {
        "commit_sha": manifest["commit_sha"],
        "commit_date": manifest["commit_date"],
        "parser_self_checks": self_checks,
        "total_audited": len(audited),
        "max_table_drift": max_table_drift,
        "d2_summary": {
            "total": len(d2_cells),
            "provably_optimal": sum(1 for c in d2_cells if c["provably_optimal"]),
            "open_tammes_count": len(d2_open),
            "note": "d=2 CP^1 ~= S^2 Tammes reference ingested; excluded from default GPU sweeps unless specifically targeted.",
        },
        "open_d3_7_count": len(open_d3_7),
        "top60_open_cells": top60,
        "cells": audited,
    }


def copy_if_needed(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
