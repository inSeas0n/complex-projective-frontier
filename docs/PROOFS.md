# Epistemic Tiering, Lean 4.36.0 Proofs & Zero-Trust Verification (`complex-projective-frontier`)

Offloaded 4-tier epistemic audit matrix and 5-stage zero-trust verification breakdown companion to [`../README.md`](../README.md). See [`FRONTIER.md`](FRONTIER.md) for headline discoveries and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III physical applications.

---

## Executive Summary & Four-Tier Epistemic Audit

Every quantitative claim in this repository is strictly segregated into four machine-auditable epistemic tiers:

| Tier | Certification Standard | Delivered Scope |
| :--- | :--- | :--- |
| **Tier 1a (Unconditional Lean 4.36.0)** | Pure `Init`-only kernel proofs (`lean -D warningAsError=true -D warn.sorry=true`), zero Mathlib, zero `sorryAx`, zero `Classical.choice`, zero `native_decide`, zero `grind`; `7/7` failing negative controls rejected. | **20 Lean files, 186 public theorems**: Welch, Complex Orthoplex, division-free Level-2 tensor Levenshtein-2, Farkas KKT, exact Hoggar `(8, 64)` ($`\mu^2 = 1/9`$), Zauner `(4, 16)` ($`\mu^2 = 1/5`$), MUB `(4, 20)` / `(3, 12)`, Hesse `(3, 9)`, ETF `(3, 6)` / `(4, 7)`, `(3, 5)` / `(4, 6)` non-tightness; **four flagship exact algebraic certificates** (`(6, 48)` $`\mathbb{Z}[\zeta_{42}]`$ AMUB, tight `(3, 15)` zero-axiom coordinate witness, closed-form `(4, 9)` zero-axiom Heron existence proof, cubic `(4, 12)` frame-potential resultant); **7 BigInt $`10^8`$-grid GoS record certs** (all broken records with `n <= 24`); and **7 $`10^{-20}`$ rational IVT minpoly certs**. |
| **Tier 1b (Conditional Lean + Rational LP)** | Exact rational Bernstein positivity certificates inside Lean 4.36.0, explicitly conditioned on the classical Koornwinder / Levenshtein positive-definiteness hypothesis `PD_Jacobi_Poly` for $`k \in \{3..8\}`$. | **45 post-Orthoplex cells** (`(3, 14)..(3, 49)` and `(4, 41)..(4, 49)`) certified via degree-$`\le 8`$ Complex Delsarte–Jacobi LP, sharpening live `GameofSloanes` (`e43ad02a`) lower bounds on all 45 cells by up to **`+0.071116`** (`(3, 39)`: `0.679744 -> 0.750860`), with 5 flagship cells kernel-checked in [`ComplexProjectiveCerts.lean`](../lean/ComplexProjectiveCerts.lean). |
| **Tier 2 (KKT / Arb / 200-Digit PSLQ)** | Clarabel SOCP Farkas KKT (`kkt_res <= 1e-10`, `comp_slack <= 1e-12`), 100-dps `python-flint` Arb rigorous enclosures, exact `verify_p61` BigInt arithmetic, and 3-run perturbation-gated 200-digit Arb/PSLQ (`eps in {0, 1e-4, 1e-13}`). | **`100%` coverage of all `178` open $`d = 3..7, n \le 49`$ cells** (`168/178` KKT-locked, including **`25/25`** `P61` cells and **`43`** KKT-locked beats vs. merged `GameofSloanes` `main` `e43ad02a`, beating **`7/7 = 100%`** of OpenAI `*_oai.txt` baselines; auditing all `21` unmerged May–Dec 2026 open PRs `#11`–`#31`, **`7`** strictly beat every pending open PR, `17` tie the best open PR within `1e-8`, and `19` are superseded by pending PRs); **`4` newly isolated exact minimal polynomials** (`(4, 9)` quadratic, `(3, 15)` quadratic, `(4, 12)` cubic, and `(7, 10)` quartic $`3481t^4 - 3036t^3 + 622t^2 - 44t + 1 = 0`$) plus `3` confirmed (`(3, 5)`, `(4, 6)`, `(3, 8)`). |
| **Tier 3 (Numerical Frontier & Pillar III)** | Zero-header SMEM FP64 `sm_89` CUDA adaptive L-BFGS/BB (`max_grad_diff = 9.615e-13`), CPU Elser RRR, and strictly CPU-only (`0 B` GPU) paired cluster bootstrap (`n_boot = 5,000`, `500` clusters). | Honest empirical reporting: `5` additional `d = 7` numerical beats (`(7, 16)..(7, 19), (7, 25)`, `kkt = 6.7e-8..3.5e-7`) excluded from PR pack as Tier 3 only; live `P61` (`25` cells) sits within `6.06e-12` of the continuous KKT floor (`0` strict 9-decimal beats); all 3 Pillar III physical benchmarks pass degenerate-cone negative controls at **`p = 0.0002 < 0.001`**. |

---

## Single-Command Zero-Trust Verification Breakdown

Running `CUDA_VISIBLE_DEVICES=-1 uv run --no-sync python verify_all.py` (or `--skip-pdf` when `tectonic` is not installed) executes all five read-only verification gates strictly on CPU (`0 B` GPU):

1. **Lean 4.36.0 Constructive Suite:** Full `Init`-only Lean 4.36.0 build, strict `-D warningAsError=true -D warn.sorry=true`, exhaustive `#print axioms` audit across all `20` files / `186` public theorems, and `7/7` failing negative controls (`scripts/audit_lean_suite.py --no-write`).
2. **Python Static & Unit Gates:** `ruff check`, `ty check`, and `pytest` (`7/7` unit & solver tests in `tests/test_cp_packing.py`).
3. **Zero-Drift BigInt & Artifact Audit:** Zero-drift BigInt re-verification of all `25` MinMax Arena `P61` baselines, `45` Delsarte degree-$`\le 8`$ certificates, Pillar III `0 B` GPU negative-control gates, all `43` archived merged-`main` KKT-locked `GameofSloanes` records, and the `7`-file dual-baseline PR pack (`SubmittedPackings/*_jde.txt`, strictly beating both merged `main` and all `21` pending PRs `#11`–`#31`).
4. **Deterministic Monograph Compile:** Offline Tectonic PDF build (`SOURCE_DATE_EPOCH=1797292800`, `0` overfull hboxes, `0` warnings) of [`paper/complex_projective_frontier.tex`](../paper/complex_projective_frontier.tex).
5. **Archival Integrity:** Cryptographic LF-only integrity audit of [`SHA256SUMS.txt`](../SHA256SUMS.txt).
