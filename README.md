# Complex Projective Packing Frontier ($\mathbb{CP}^{d-1}$)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25240563.svg)](https://doi.org/10.5281/zenodo.25240563)
[![CI](https://github.com/inSeas0n/complex-projective-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/complex-projective-frontier/actions/workflows/ci.yml)

**Constructive `Init`-Only Lean 4.36.0 Bounds, Exact Algebraic Certificates (`(6,48)`, `(3,15)`, `(4,9)`, `(4,12)`), Degree-8 Rational Delsarte–Jacobi Lower Bounds, Dual-Baseline `GameofSloanes` Record Audit (43 Beats vs. Merged `main`, 7 Strictly Beating All 21 Pending Open PRs), and Physical MIMO / QST / Sparse Recovery Benchmarks**

- **Author:** Jordan D. Endres (Independent Researcher · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **Archival DOIs:** Version `v1.0.0` [`10.5281/zenodo.25240563`](https://doi.org/10.5281/zenodo.25240563) · Concept (all versions) [`10.5281/zenodo.25240562`](https://doi.org/10.5281/zenodo.25240562) · Monograph PDF on [v1.0.0 Release](https://github.com/inSeas0n/complex-projective-frontier/releases/tag/v1.0.0)
- **Licenses:** Hybrid — `MIT` for code ([LICENSE](LICENSE)), `CC0-1.0` for coordinates, datasets, and witnesses ([LICENSE-DATA-CC0](LICENSE-DATA-CC0)), `CC-BY-4.0` for the technical monograph ([LICENSE-DOCS-CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0))
- **Status:** Release `v1.0.0` archived on Zenodo; dry-run submission packets staged locally (`external_submission_executed: false`, `external_pr_uploaded: false`).

---

## Executive Summary & Epistemic Tiering

Every quantitative claim in this repository is strictly segregated into four machine-auditable epistemic tiers:

| Tier | Certification Standard | Delivered Scope |
| :--- | :--- | :--- |
| **Tier 1a (Unconditional Lean 4.36.0)** | Pure `Init`-only kernel proofs (`lean -D warningAsError=true -D warn.sorry=true`), zero Mathlib, zero `sorryAx`, zero `Classical.choice`, zero `native_decide`, zero `grind`; `7/7` failing negative controls rejected. | **20 Lean files, 186 public theorems**: Welch, Complex Orthoplex, division-free Level-2 tensor Levenshtein-2, Farkas KKT, exact Hoggar `(8,64)` ($\mu^2 = 1/9$), Zauner `(4,16)` ($\mu^2 = 1/5$), MUB `(4,20)` / `(3,12)`, Hesse `(3,9)`, ETF `(3,6)` / `(4,7)`, `(3,5)` / `(4,6)` non-tightness; **four flagship exact algebraic certificates** (`(6,48)` $\mathbb{Z}[\zeta_{42}]$ AMUB, tight `(3,15)` zero-axiom coordinate witness, closed-form `(4,9)` zero-axiom Heron existence proof, cubic `(4,12)` frame-potential resultant); **7 BigInt $10^8$-grid GoS record certs** (all broken records with `n <= 24`); and **7 $10^{-20}$ rational IVT minpoly certs**. |
| **Tier 1b (Conditional Lean + Rational LP)** | Exact rational Bernstein positivity certificates inside Lean 4.36.0, explicitly conditioned on the classical Koornwinder / Levenshtein positive-definiteness hypothesis `PD_Jacobi_Poly` for $`k \in \{3..8\}`$. | **45 post-Orthoplex cells** (`(3,14)..(3,49)` and `(4,41)..(4,49)`) certified via degree-$`\le 8`$ Complex Delsarte–Jacobi LP, sharpening live `GameofSloanes` (`e43ad02a`) lower bounds on all 45 cells by up to **`+0.071116`** (`(3,39)`: `0.679744 -> 0.750860`), with 5 flagship cells kernel-checked in `ComplexProjectiveCerts.lean`. |
| **Tier 2 (KKT / Arb / 200-Digit PSLQ)** | Clarabel SOCP Farkas KKT (`kkt_res <= 1e-10`, `comp_slack <= 1e-12`), 100-dps `python-flint` Arb rigorous enclosures, exact `verify_p61` BigInt arithmetic, and 3-run perturbation-gated 200-digit Arb/PSLQ (`eps in {0, 1e-4, 1e-13}`). | **`100%` coverage of all `178` open $d=3..7, n \le 49$ cells** (`168/178` KKT-locked, including **`25/25`** `P61` cells and **`43`** KKT-locked beats vs. merged `GameofSloanes` `main` `e43ad02a`, beating **`7/7 = 100%`** of OpenAI `*_oai.txt` baselines; auditing all `21` unmerged May–Dec 2026 open PRs `#11`–`#31`, **`7`** strictly beat every pending open PR, `17` tie the best open PR within `1e-8`, and `19` are superseded by pending PRs); **`4` newly isolated exact minimal polynomials** (`(4,9)` quadratic, `(3,15)` quadratic, `(4,12)` cubic, and `(7,10)` quartic $3481t^4 - 3036t^3 + 622t^2 - 44t + 1 = 0$) plus `3` confirmed (`(3,5)`, `(4,6)`, `(3,8)`). |
| **Tier 3 (Numerical Frontier & Pillar III)** | Zero-header SMEM FP64 `sm_89` CUDA adaptive L-BFGS/BB (`max_grad_diff = 9.615e-13`), CPU Elser RRR, and strictly CPU-only (`0 B` GPU) paired cluster bootstrap (`n_boot = 5,000`, `500` clusters). | Honest empirical reporting: `5` additional `d=7` numerical beats (`(7,16)..(7,19),(7,25)`, `kkt = 6.7e-8..3.5e-7`) excluded from PR pack as Tier 3 only; live `P61` (`25` cells) sits within `6.06e-12` of the continuous KKT floor (`0` strict 9-decimal beats); all 3 Pillar III physical benchmarks pass degenerate-cone negative controls at **`p = 0.0002 < 0.001`**. |

---

## Headline Discoveries

### 1. Exact $\mathbb{F}_7$ Multiplicative-Character Gauss-Sum 8-Basis `(6, 48)` Packing ($\mu = \sqrt{7}/6$)

Blind `sm_89` CUDA optimization spontaneously converged onto the tight ($S = 8 I_6$) union of 8 orthonormal bases in $\mathbb{C}^6$ whose entries (rotating the universal MUB basis to $I_6$) are exact 42nd roots of unity $\frac{1}{\sqrt{6}} \zeta_7^{t \cdot 3^r} \zeta_6^{r c}$ ($t \in \mathbb{F}_7$, $`r, c \in \{0,\dots,5\}`$), corresponding to the $q = 7$ multiplicative-character Gauss-sum AMUB (Klappenecker–Rötteler–Shparlinski–Winterhof; Shparlinski–Winterhof), which was absent from live `gnikylime/GameofSloanes` (`e43ad02a`):

- **Shatters six consecutive merged `main` (`e43ad02a`) records and four pending-PR frontiers:** `(6, 48)` (`0.46253866 -> 0.44095855`, **`-0.02158` = `-4.67%`** vs. merged `main`; ties unmerged Dec 11 PR `#31` by `RyanFDing`, which lacked formal proof and omitted `(6, 44)`–`(6, 47)`), `(6, 47)` (`-3.83%` vs. PR `#24`), `(6, 46)` (`-3.17%` vs. PR `#20`), `(6, 45)` (`-2.25%` vs. PR `#17`), `(6, 44)` (`-1.11%` vs. PR `#17` & OpenAI baseline), and `(6, 43)` (`-0.00094` vs. merged `main`; pending PR `#26` pushes `(6, 43)` further to `0.44051387`).
- **Unconditionally certified in Lean 4.36.0:** [Cert_Exact_6x48_Zeta42.lean](lean/certs/Cert_Exact_6x48_Zeta42.lean) verifies the exact cyclotomic ring $\mathbb{Z}[\zeta_6, \zeta_7]$, exact norms, exact 4-value spectrum $`\{0, 1/36, 6/36, 7/36\}`$ across all `1,128` pairs, exact tightness $S = 8 I_6$, and strict rational dominance over all six live `main` tables.
- **Add-1 deepest-hole continuation** from `(6, 48)` also improved `(6, 49)` to `0.46307502` (`-0.00283` vs. merged `main` `0.46590261`, and `-0.00259` = `-0.56%` below pending PR `#24` `0.46566441`, KKT-locked to `1.08e-12`).

### 2. Dual-Baseline `GameofSloanes` Record Audit (43 vs. Merged `main`; 7 Strictly Beating All 21 Pending Open PRs)

Because `gnikylime/GameofSloanes` `main` (`e43ad02ab7830cb7d0352d9e415c99f7f2014077`, Apr 28, 2026) carries a backlog of `21` unmerged May–Dec 2026 pull requests (`#11`–`#31`, covering `70` unique cells; audited in [gameofsloanes_open_prs_snapshot_2026-12-15.json](artifacts/baselines/gameofsloanes_open_prs_snapshot_2026-12-15.json)), we report **both** baselines transparently in [PR_SUMMARY.md](artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md):

- **vs. Merged `main` (`e43ad02a`):** **`43` strictly KKT-locked records** (`kkt_res <= 1e-10`, `comp_slack <= 1e-12`, 100-dps Arb enclosed, zero-drift 16-digit `.txt` beat `>= 1e-8`, archived in `artifacts/frontier/gos_records/`), beating **`7/7` (100%)** of live OpenAI `*_oai.txt` baselines (`(5,47)`, `(5,49)`, `(6,40)`, `(6,41)`, `(6,42)`, `(6,44)`, `(7,29)`). All `7` broken `main` records with `n <= 24` carry exact BigInt $10^8$-grid Lean certificates (`lean/certs/Cert_GoS_*.lean`).
- **vs. Merged `main` + All `21` Pending Open PRs (`#11`–`#31`):** **`7` strictly best-known records** staged cleanly in `artifacts/submissions/game_of_sloanes_pr_pack/SubmittedPackings/*_jde.txt` (`(6,47)` `-1.76e-2` vs. `#24`, `(6,46)` `-1.45e-2` vs. `#20`, `(6,45)` `-1.02e-2` vs. `#17`, `(6,44)` `-4.94e-3` vs. `#17`, `(6,49)` `-2.59e-3` vs. `#24`, `(7,21)` `-6.64e-5` vs. `#24` with Lean cert `Cert_GoS_7x21.lean`, and `(4,49)` `-1.83e-7` vs. `#19`), plus **`17` independent KKT-locked ties** (`|delta| < 1e-8`, including `(6,48)` tying PR `#31` at $\sqrt{7}/6$) and `19` cells superseded by pending PRs `#17`–`#30`.

### 3. Four Newly Isolated 200-Digit PSLQ Minimal Polynomials & Three Exact Tier 1a Algebraic Lean Proofs

| `(d, n)` | Minimal Polynomial $P(\mu^2) = 0$ | Exact Form / 12-Digit $\mu$ | Exact Algebraic Structure | Tier 1a Lean Cert |
| :---: | :--- | :--- | :--- | :--- |
| `(3, 15)` | $16t^2 - 9t + 1 = 0$ | $\mu = (1+\sqrt{17})/8$, $\mu^2 = (9+\sqrt{17})/32$ | Tight ($S = 5I_3$), exact $\mathbb{Z}[\sqrt{17},\sqrt{2},A,i]$ | [Cert_Exact_3x15_Tight.lean](lean/certs/Cert_Exact_3x15_Tight.lean) (`[]` axioms) |
| `(4, 9)` | $5t^2 - 7t + 1 = 0$ | $\mu^2 = (7-\sqrt{29})/10$, $0.401850120426$ | 2-distance $\mathbb{Z}_3\times\mathbb{Z}_2 + \mathbb{Z}_3$, Heron $H > 0$ | [Cert_Exact_4x9_Algebraic.lean](lean/certs/Cert_Exact_4x9_Algebraic.lean) (`[]` axioms) |
| `(4, 12)` | $81t^3 - 56t^2 + 13t - 1 = 0$ | Cubic root, $0.427742319978$ | Equiangular (`66/66`), $99t = \lambda^2 - 6\lambda + 27$ | [Cert_Exact_4x12_Cubic.lean](lean/certs/Cert_Exact_4x12_Cubic.lean) |
| `(7, 10)` | $3481t^4 - 3036t^3 + 622t^2 - 44t + 1 = 0$ | Quartic root, $0.221572448328$ | Equiangular (`45/45`), $3+3+1$ $S$-spectrum | [Cert_MinPoly_7x10.lean](lean/certs/Cert_MinPoly_7x10.lean) |
| `(3, 5)` | $9t^2 - 7t + 1 = 0$ | $\mu^2 = (7-\sqrt{13})/18$, $0.434258545911$ | Confirmed non-tight | [Cert_MinPoly_3x5.lean](lean/certs/Cert_MinPoly_3x5.lean) |
| `(4, 6)` | $28t - 3 = 0$ | $\mu^2 = 3/28$, $0.327326835354$ | Confirmed non-tight | [Cert_MinPoly_4x6.lean](lean/certs/Cert_MinPoly_4x6.lean) |
| `(3, 8)` | $4t - 1 = 0$ | $\mu^2 = 1/4$, $0.5$ | Confirmed non-tight | [Cert_MinPoly_3x8.lean](lean/certs/Cert_MinPoly_3x8.lean) |

### 4. Physical Applications (Pillar III — Strictly CPU-Only, `0 B` GPU)

- **Non-Coherent MIMO & Beamforming:** `cp_opt` significantly outperforms DFT subspaces, real $\mathrm{Gr}(1, d)$, Haar random, and degenerate-cone codebooks at moderate/high SNR (e.g., `(3, 16)` Rician $N_r = 2$, 20 dB: SER `0.0085` vs DFT `0.0126`, `p = 0.0002`, and real `Gr(1, 3)` `0.0139`, `p = 0.0002`).
- **Physical Finite-Shot QST (Conic-Weighted LP / No-Click POVM, Whitening Banned):** In $d = 3$, overcomplete Conic-Weighted KKT-locked packings `(3, 16)`, `(3, 24)`, `(3, 32)` achieve `0.0%` wasted shots and reduce finite-shot infidelity below exact 2-designs (Hesse SIC and 4-MUB), while at `(4, 32)` non-tight conic-weight imbalance flips the advantage back to exact 2-designs, exposing a genuine dimension-dependent phase boundary.
- **Complex $k$-Sparse Recovery (OMP + Clarabel BPDN):** Low-coherence `cp_opt` dictionaries deliver strong OMP gains at $k = 2, 3$ (e.g., `(4, 24)` $k=2$: `53.2%` vs DFT `35.8%`; `(6, 24)` $k=3$: `66.0%` vs DFT `51.6%`), while average-case $\ell_1$ BPDN beyond the Welch threshold exhibits Gram-spectrum sensitivity rather than monotonic $\mu$-dependence.

---

## Single-Command Zero-Trust Verification

Run all verification gates strictly CPU-only (`CUDA_VISIBLE_DEVICES='-1'`, `0 B` GPU):

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'
uv run --no-sync python verify_all.py
```

This checks:
1. Full `Init`-only Lean 4.36.0 build, strict `-D warningAsError=true -D warn.sorry=true`, exhaustive `#print axioms` audit across all `20` files / `186` public theorems, and `7/7` failing negative controls.
2. `ruff check`, `ty check`, and `pytest` (`7/7` unit & solver tests).
3. Zero-drift BigInt re-verification of all `25` MinMax Arena `P61` baselines, `45` Delsarte degree-$`\le 8`$ certificates, Pillar III `0 B` GPU negative-control gates, all `43` archived merged-`main` KKT-locked `GameofSloanes` records, and the `7`-file dual-baseline PR pack (`SubmittedPackings/*_jde.txt`, strictly beating both merged `main` and all `21` pending PRs `#11`–`#31`).
4. Deterministic offline Tectonic PDF build (`SOURCE_DATE_EPOCH=1797292800`, `0` overfull hboxes, `0` warnings) of [paper/complex_projective_frontier.tex](paper/complex_projective_frontier.tex).
5. Cryptographic LF-only integrity audit of [SHA256SUMS.txt](SHA256SUMS.txt).

---

## Attribution, AI Disclosure & Affiliation Disclaimer

- **Author & Verification:** Conceived, steered, audited, and machine-verified by **Jordan D. Endres** (Independent Researcher, [`https://jordanendres.com`](https://jordanendres.com), ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)).
- **AI Assistance Disclosure:** Portions of the Lean 4.36.0 proof engineering, zero-header `sm_89` CUDA NVRTC kernel implementation, Python verification harnesses, and manuscript drafting were developed with **Gemini 4 Neon xHigh** assistance under strict human oversight and zero-trust mechanical verification (Lean kernel, Arb interval arithmetic, BigInt `verify_p61`, and paired cluster bootstrap).
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
