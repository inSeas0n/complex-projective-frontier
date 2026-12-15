#!/usr/bin/env python3
"""Phase 0 Stage 0: Snapshot & audit all 25 P61 cells + GameofSloanes (d=2..7, n<=49 + 8x64)."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

from cp_packing.baselines import (
    BASELINES_DIR,
    GOS_SNAPSHOT_DIR,
    P61_SNAPSHOT_PATH,
    audit_gos_baselines,
    audit_p61_baselines,
    snapshot_gameofsloanes,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    ap = argparse.ArgumentParser(description="Snapshot and audit P61 + GameofSloanes baselines")
    ap.add_argument(
        "--gos-clone",
        type=Path,
        default=REPO_ROOT / "artifacts" / "tmp" / "GameofSloanes",
        help="Path to local gnikylime/GameofSloanes clone",
    )
    ap.add_argument("--skip-snapshot", action="store_true", help="Use existing pinned snapshot")
    ap.add_argument("--delsarte-json", type=Path, default=None, help="Optional Delsarte bounds JSON to merge")
    args = ap.parse_args()

    if not args.skip_snapshot:
        if not (args.gos_clone / "README.md").exists():
            raise SystemExit(
                f"FAIL: GameofSloanes clone not found at {args.gos_clone}. "
                "Clone https://github.com/gnikylime/GameofSloanes first or pass --skip-snapshot."
            )
        sha = subprocess.check_output(
            ["git", "-C", str(args.gos_clone), "rev-parse", "HEAD"], text=True
        ).strip()
        cdate = subprocess.check_output(
            ["git", "-C", str(args.gos_clone), "log", "-1", "--format=%cI"], text=True
        ).strip()
        manifest = snapshot_gameofsloanes(args.gos_clone, sha, cdate, GOS_SNAPSHOT_DIR)
        print(
            f"[GameofSloanes] Snapshotted {manifest['total_cells_snapshotted']} cells at commit {sha[:12]} ({cdate})"
        )

    p61_audit = audit_p61_baselines(P61_SNAPSHOT_PATH)
    (BASELINES_DIR / "p61_baseline_audit.json").write_text(
        json.dumps(p61_audit, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(
        f"[P61 Audit] {p61_audit['total_cells']} cells | zero_drift={p61_audit['zero_drift_all']} | "
        f"tight={p61_audit['tight_count']}/25 | non_tight={p61_audit['non_tight_count']}/25 | "
        f"complex={p61_audit['genuinely_complex_count']}/25"
    )

    delsarte_map = None
    if args.delsarte_json and args.delsarte_json.exists():
        ddata = json.loads(args.delsarte_json.read_text(encoding="utf-8"))
        delsarte_map = {(int(r["d"]), int(r["n"])): r for r in ddata.get("certified_cells", [])}

    gos_audit = audit_gos_baselines(GOS_SNAPSHOT_DIR, delsarte_bounds=delsarte_map)
    (BASELINES_DIR / "gos_baseline_audit.json").write_text(
        json.dumps(gos_audit, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(
        f"[GameofSloanes Audit] {gos_audit['total_audited']} cells | "
        f"max_table_drift={gos_audit['max_table_drift']:.3e} | "
        f"open_d3_7={gos_audit['open_d3_7_count']} | top60_selected={len(gos_audit['top60_open_cells'])}"
    )
    for chk in gos_audit["parser_self_checks"]["checks"]:
        print(
            f"  [Self-Check] {chk['label']} ({chk['d']},{chk['n']}): "
            f"parsed={chk['parsed_mu']:.10f} vs exact={chk['expected_mu']:.10f} (err={chk['abs_err']:.2e})"
        )
    print("\nTop-15 Highest-Headroom Open Cells (d=3..7, n<=49):")
    for idx, c in enumerate(gos_audit["top60_open_cells"][:15], 1):
        print(
            f"  {idx:2d}. ({c['d']},{c['n']:2d}) live={c['parsed_mu']:.8f} [{c['creator']:4s}] "
            f"lb={c['effective_lb']:.8f} ({c['effective_lb_name']}) "
            f"rel_gap={100*c['headroom_rel']:5.2f}% tight={c['is_tight']}"
        )


if __name__ == "__main__":
    sys.exit(main())
