#!/usr/bin/env python3
"""Phase 0 Stage 0b: Certify degree <= 8 rational Complex Delsarte-Jacobi LP bounds on post-Orthoplex cells
and re-rank the Top-60 highest-headroom open cells."""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from cp_packing.baselines import BASELINES_DIR, GOS_SNAPSHOT_DIR, audit_gos_baselines
from cp_packing.delsarte_lp import certify_cell_delsarte

REPO_ROOT = Path(__file__).resolve().parents[1]
DELSARTE_DIR = REPO_ROOT / "artifacts" / "delsarte"


def main() -> None:
    DELSARTE_DIR.mkdir(parents=True, exist_ok=True)
    gos_base = json.loads((BASELINES_DIR / "gos_baseline_audit.json").read_text(encoding="utf-8"))

    # Scan all post-Orthoplex cells d in {3..7}, n > d*(d+1) and n <= 49 (plus d=2 sanity check if desired)
    targets = [
        (int(c["d"]), int(c["n"]), float(c["table_lb"]), float(c["parsed_mu"]))
        for c in gos_base["cells"]
        if 3 <= int(c["d"]) <= 7 and int(c["n"]) > int(c["d"]) * (int(c["d"]) + 1) and int(c["n"]) <= 49
    ]
    print(f"[Delsarte-Jacobi] Scanning {len(targets)} post-Orthoplex cells (d=3..7, d(d+1) < n <= 49)...")

    certified: list[dict] = []
    sharpened_vs_gos = 0
    t0 = time.perf_counter()

    for d, n, table_lb, live_mu in targets:
        # Try degree 8 first, fallback to degree 6 if needed
        cert = certify_cell_delsarte(d, n, max_degree=8, min_degree=3)
        if cert is None:
            cert = certify_cell_delsarte(d, n, max_degree=6, min_degree=3)
        if cert is not None:
            cert["gos_table_lb"] = table_lb
            cert["gos_live_mu"] = live_mu
            cert["beats_gos_table_lb"] = bool(cert["mu_lb"] > table_lb + 1e-8)
            cert["gain_over_gos_lb"] = cert["mu_lb"] - table_lb
            if cert["beats_gos_table_lb"]:
                sharpened_vs_gos += 1
            certified.append(cert)
            mark = "*** BEATS GoS LB ***" if cert["beats_gos_table_lb"] else "    beats Lev2"
            print(
                f"  ({d},{n:2d}) deg={cert['degree']} Bdeg={cert['bernstein_deg']:2d} [{cert['solver'][:8]}] "
                f"mu_lb={cert['mu_lb']:.8f} (tau={cert['tau_num']}/{cert['tau_den']}) "
                f"vs GoS_LB={table_lb:.8f} live={live_mu:.8f} {mark}"
            )

    dt = time.perf_counter() - t0
    out = {
        "max_degree": 8,
        "scanned_post_orthoplex": len(targets),
        "certified_count": len(certified),
        "sharpened_vs_gos_table_lb": sharpened_vs_gos,
        "elapsed_sec": round(dt, 2),
        "certified_cells": certified,
    }
    out_path = DELSARTE_DIR / "delsarte_deg8_certs.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"\n[Delsarte Summary] Certified {len(certified)}/{len(targets)} cells in {dt:.1f}s | "
        f"strictly sharpened GameofSloanes table LB on {sharpened_vs_gos} cells -> {out_path}"
    )

    # Re-run GameofSloanes audit merging Delsarte bounds & emit final Top-60 headroom radar
    dmap = {(int(r["d"]), int(r["n"])): r for r in certified}
    gos_merged = audit_gos_baselines(GOS_SNAPSHOT_DIR, delsarte_bounds=dmap)
    (BASELINES_DIR / "gos_baseline_audit.json").write_text(
        json.dumps(gos_merged, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    (BASELINES_DIR / "top60_headroom_radar.json").write_text(
        json.dumps(
            {
                "commit_sha": gos_merged["commit_sha"],
                "delsarte_certified_count": len(certified),
                "sharpened_vs_gos_table_lb": sharpened_vs_gos,
                "top60_open_cells": gos_merged["top60_open_cells"],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print("\nTop-20 Highest-Headroom Open Cells (Post-Delsarte Sharpening):")
    for idx, c in enumerate(gos_merged["top60_open_cells"][:20], 1):
        print(
            f"  {idx:2d}. ({c['d']},{c['n']:2d}) live={c['parsed_mu']:.8f} [{c['creator']:4s}] "
            f"lb={c['effective_lb']:.8f} ({c['effective_lb_name']}) rel_gap={100*c['headroom_rel']:5.2f}%"
        )


if __name__ == "__main__":
    sys.exit(main())
