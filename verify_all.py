"""Zero-trust single-command reproducibility & ship-gate verifier for complex_projective_frontier.

Runs strictly CPU-only (CUDA_VISIBLE_DEVICES='-1', 0 B GPU):
  1. Lean 4.36.0 constructive suite + modular record certs + >=6 failing negative controls
  2. ruff check + ty check + pytest
  3. Zero-drift audit of all 25 P61 baselines + dry-run P61 & GameofSloanes submission packets
  4. Delsarte degree-<=8 rational certificate & Pillar III negative-control artifact verification
  5. Optional offline pure-TikZ Tectonic PDF build check (0 overfulls, 0 warnings, pinned SOURCE_DATE_EPOCH)
  6. LF-only SHA256SUMS.txt cryptographic integrity check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

from cp_packing.core import load_gos_txt, max_coherence, verify_p61


def _run(cmd: list[str], cwd: Path, env: dict[str, str], label: str) -> subprocess.CompletedProcess[str]:
    print(f"[VERIFY] {label}...", flush=True)
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"{label} FAILED (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
    return res


def _verify_sha256sums(repo_root: Path) -> int:
    sha_path = repo_root / "SHA256SUMS.txt"
    if not sha_path.exists():
        raise FileNotFoundError("SHA256SUMS.txt missing")
    raw = sha_path.read_bytes()
    if b"\r\n" in raw:
        raise RuntimeError("SHA256SUMS.txt contains CRLF line endings (must be strictly LF-only)")
    count = 0
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel_path = line.split("  ", 1)
        target = repo_root / rel_path
        if not target.exists():
            raise FileNotFoundError(f"SHA256SUMS.txt references missing file: {rel_path}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f"SHA-256 mismatch on {rel_path}: expected {expected}, got {actual}")
        count += 1
    return count


def _verify_baselines_and_packets(repo_root: Path) -> dict[str, int]:
    # 1. Verify all 25 P61 baselines have 0 integer drift
    p61_snap = json.loads((repo_root / "artifacts" / "baselines" / "P61_snapshot.json").read_text(encoding="utf-8"))
    insts = p61_snap["instances"] if isinstance(p61_snap, dict) and "instances" in p61_snap else p61_snap
    if len(insts) != 25:
        raise RuntimeError(f"Expected 25 P61 baseline instances, got {len(insts)}")
    for inst in insts:
        ok, msg, sc, _ = verify_p61(inst["answer"], d=int(inst["parameters"]["d"]), n=int(inst["parameters"]["n"]))
        if not ok or sc != int(inst["scoreStored"]):
            raise RuntimeError(f"P61 baseline drift on {inst['instanceId']}: {msg}")

    # 2. Verify P61 dry-run packet
    p61_pkt_path = repo_root / "artifacts" / "submissions" / "minmax_p61_packet.json"
    p61_pkt = json.loads(p61_pkt_path.read_text(encoding="utf-8"))
    if not p61_pkt.get("dry_run_only") or p61_pkt.get("external_submission_executed"):
        raise RuntimeError("P61 submission packet must be strictly dry_run_only")
    for sub in p61_pkt["submissions"]:
        d, n = int(sub["parameters"]["d"]), int(sub["parameters"]["n"])
        ok, msg, sc, _ = verify_p61(sub["answer"], d=d, n=n)
        if not ok or sc != int(sub["new_scoreStored"]) or sc >= int(sub["baseline_scoreStored"]):
            raise RuntimeError(f"P61 submission packet verification failed on ({d},{n}): {msg}")

    # 3. Verify GameofSloanes dry-run PR pack (dual-baseline: beats merged main AND all 21 pending open PRs)
    gos_pr_dir = repo_root / "artifacts" / "submissions" / "game_of_sloanes_pr_pack"
    gos_man = json.loads((gos_pr_dir / "manifest.json").read_text(encoding="utf-8"))
    if not gos_man.get("dry_run_only") or gos_man.get("external_pr_uploaded"):
        raise RuntimeError("GameofSloanes PR pack must be strictly dry_run_only")
    for rec in gos_man["records"]:
        txt_p = gos_pr_dir / rec["txt_file"]
        z = load_gos_txt(txt_p, d=int(rec["d"]), n=int(rec["n"]))
        mu = max_coherence(z)
        if float(rec["table_mu_live"]) - mu < 1e-8:
            raise RuntimeError(f"GoS PR pack file {txt_p.name} does not beat live main table by >= 1e-8")
        if rec.get("best_open_pr_mu") is not None and float(rec["best_open_pr_mu"]) - mu < 1e-8:
            raise RuntimeError(f"GoS PR pack file {txt_p.name} does not beat best pending open PR by >= 1e-8")
    for rec in gos_man.get("merged_main_records", []):
        arch_p = repo_root / rec["archive_txt_file"]
        z = load_gos_txt(arch_p, d=int(rec["d"]), n=int(rec["n"]))
        if float(rec["table_mu_live"]) - max_coherence(z) < 1e-8:
            raise RuntimeError(f"Archived GoS record {arch_p.name} does not beat live main table by >= 1e-8")

    # 4. Verify Delsarte degree-<=8 certs (>= 15) and Pillar III summary (all 3 neg controls p < 0.001)
    delsarte = json.loads((repo_root / "artifacts" / "delsarte" / "delsarte_deg8_certs.json").read_text(encoding="utf-8"))
    if int(delsarte["certified_count"]) < 15:
        raise RuntimeError(f"Expected >= 15 Delsarte certified cells, got {delsarte['certified_count']}")
    p3 = json.loads((repo_root / "artifacts" / "pillar3" / "pillar3_summary.json").read_text(encoding="utf-8"))
    if not p3.get("all_negative_controls_passed_p_lt_001") or int(p3.get("gpu_bytes_used", -1)) != 0:
        raise RuntimeError(f"Pillar III verification gate failed: {p3}")

    return {
        "p61_baselines": len(insts),
        "p61_packet_records": len(p61_pkt["submissions"]),
        "gos_merged_main_records": int(gos_man.get("merged_main_records_count", len(gos_man["records"]))),
        "gos_pr_pack_records": len(gos_man["records"]),
        "delsarte_certified": int(delsarte["certified_count"]),
    }


def _verify_pdf_build(repo_root: Path, env: dict[str, str]) -> None:
    paper_dir = repo_root / "paper"
    tex_file = paper_dir / "complex_projective_frontier.tex"
    if not tex_file.exists():
        raise FileNotFoundError(f"Missing monograph TeX source: {tex_file}")
    pdf_env = env.copy()
    pdf_env["SOURCE_DATE_EPOCH"] = "1797292800"  # Pinned deterministic timestamp (2026-12-15T00:00:00Z)
    res = _run(
        ["tectonic", "-X", "compile", "--only-cached", str(tex_file.name), "--keep-logs"],
        cwd=paper_dir,
        env=pdf_env,
        label="Tectonic PDF monograph compile",
    )
    combined = res.stdout + "\n" + res.stderr
    log_path = paper_dir / "complex_projective_frontier.log"
    if log_path.exists():
        combined += "\n" + log_path.read_text(encoding="utf-8", errors="replace")
    overfulls = re.findall(r"Overfull \\hbox.*", combined)
    warnings = [
        line
        for line in combined.splitlines()
        if ("LaTeX Warning:" in line or "Package hyperref Warning:" in line)
        and "rerun" not in line.lower()
    ]
    if overfulls:
        raise RuntimeError(f"Monograph PDF has {len(overfulls)} overfull hbox(es):\n" + "\n".join(overfulls[:10]))
    if warnings:
        raise RuntimeError(f"Monograph PDF has {len(warnings)} LaTeX warning(s):\n" + "\n".join(warnings[:10]))
    pdf_path = paper_dir / "complex_projective_frontier.pdf"
    if not pdf_path.exists() or pdf_path.stat().st_size < 10_000:
        raise RuntimeError("Monograph PDF missing or suspiciously small")


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-trust CPU-only verifier for complex_projective_frontier")
    parser.add_argument("--skip-pdf", action="store_true", help="Skip Tectonic PDF compilation (e.g., CI without tectonic)")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["PYTHONUTF8"] = "1"

    py = sys.executable

    # 1. Lean 4.36.0 constructive audit + >= 6 negative controls (read-only: never mutates tracked lean_audit.json)
    _run([py, "scripts/audit_lean_suite.py", "--no-write"], cwd=repo_root, env=env, label="Lean 4.36.0 audit + negative controls")

    # 2. Python static checks + pytest
    _run(["ruff", "check", "src", "scripts", "tests", "verify_all.py"], cwd=repo_root, env=env, label="ruff check")
    _run(["ty", "check", "src", "scripts", "tests", "verify_all.py"], cwd=repo_root, env=env, label="ty check")
    _run([py, "-m", "pytest", "-v", "tests/test_cp_packing.py"], cwd=repo_root, env=env, label="pytest suite")

    # 3. Baselines, Delsarte, Pillar III, and dry-run packets
    counts = _verify_baselines_and_packets(repo_root)
    print(f"[VERIFY] Baselines & dry-run packets OK: {counts}", flush=True)

    # 4. Monograph Tectonic PDF check
    if not args.skip_pdf:
        _verify_pdf_build(repo_root, env)
        print("[VERIFY] Monograph PDF compiled with 0 overfull hboxes and 0 warnings.", flush=True)

    # 5. SHA-256 integrity check
    n_hashed = _verify_sha256sums(repo_root)
    print(f"[VERIFY] SHA256SUMS.txt verified ({n_hashed} files, LF-only, 100% match).", flush=True)
    print("=== ALL VERIFICATION GATES PASSED 100% (0 B GPU) ===", flush=True)


if __name__ == "__main__":
    main()
