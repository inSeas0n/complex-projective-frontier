# Headline Discoveries, Dual-Baseline `GameofSloanes` Audit & Repository Layout (`complex-projective-frontier`)

Offloaded detailed frontier discoveries, dual-baseline `GameofSloanes` record tables, 200-digit PSLQ minimal polynomials, and repository layout companion to [`../README.md`](../README.md). See [`PROOFS.md`](PROOFS.md) for the complete 4-tier epistemic breakdown and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III physical applications.

---

## 1. Exact $`\mathbb{F}_7`$ Multiplicative-Character Gauss-Sum 8-Basis `(6, 48)` Packing ($`\mu = \sqrt{7}/6`$)

Blind `sm_89` CUDA optimization spontaneously converged onto the tight ($`S = 8 I_6`$) union of 8 orthonormal bases in $`\mathbb{C}^6`$ whose entries (rotating the universal MUB basis to $`I_6`$) are exact 42nd roots of unity $`\frac{1}{\sqrt{6}} \zeta_7^{t \cdot 3^r} \zeta_6^{r c}`$ ($`t \in \mathbb{F}_7`$, $`r, c \in \{0, \dots, 5\}`$), corresponding to the $`q = 7`$ multiplicative-character Gauss-sum AMUB (Klappenecker–Rötteler–Shparlinski–Winterhof; Shparlinski–Winterhof), which was absent from live `gnikylime/GameofSloanes` (`e43ad02a`):

- **Shatters six consecutive merged `main` (`e43ad02a`) records and four pending-PR frontiers:** `(6, 48)` (`0.46253866 -> 0.44095855`, **`-0.02158` = `-4.67%`** vs. merged `main`; ties unmerged Dec 11 PR `#31` by `RyanFDing`, which lacked formal proof and omitted `(6, 44)`–`(6, 47)`), `(6, 47)` (`-3.83%` vs. PR `#24`), `(6, 46)` (`-3.17%` vs. PR `#20`), `(6, 45)` (`-2.25%` vs. PR `#17`), `(6, 44)` (`-1.11%` vs. PR `#17` & OpenAI baseline), and `(6, 43)` (`-0.00094` vs. merged `main`; pending PR `#26` pushes `(6, 43)` further to `0.44051387`).
- **Unconditionally certified in Lean 4.36.0:** [`Cert_Exact_6x48_Zeta42.lean`](../lean/certs/Cert_Exact_6x48_Zeta42.lean) verifies the exact cyclotomic ring $`\mathbb{Z}[\zeta_6, \zeta_7]`$, exact norms, exact 4-value spectrum $`\{0, 1/36, 6/36, 7/36\}`$ across all `1,128` pairs, exact tightness $`S = 8 I_6`$, and strict rational dominance over all six live `main` tables.
- **Add-1 deepest-hole continuation** from `(6, 48)` also improved `(6, 49)` to `0.46307502` (`-0.00283` vs. merged `main` `0.46590261`, and `-0.00259` = `-0.56%` below pending PR `#24` `0.46566441`, KKT-locked to `1.08e-12`).

---

## 2. Dual-Baseline `GameofSloanes` Record Audit (43 vs. Merged `main`; 7 Strictly Beating All 21 Pending Open PRs)

Because `gnikylime/GameofSloanes` `main` (`e43ad02ab7830cb7d0352d9e415c99f7f2014077`, Apr 28, 2026) carries a backlog of `21` unmerged May–Dec 2026 pull requests (`#11`–`#31`, covering `70` unique cells; audited in [`gameofsloanes_open_prs_snapshot_2026-12-15.json`](../artifacts/baselines/gameofsloanes_open_prs_snapshot_2026-12-15.json)), we report **both** baselines transparently in [`PR_SUMMARY.md`](../artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md) (dry-run submission packets staged locally: `external_submission_executed: false`, `external_pr_uploaded: false`):

- **vs. Merged `main` (`e43ad02a`):** **`43` strictly KKT-locked records** (`kkt_res <= 1e-10`, `comp_slack <= 1e-12`, 100-dps Arb enclosed, zero-drift 16-digit `.txt` beat `>= 1e-8`, archived in `artifacts/frontier/gos_records/`), beating **`7/7` (100%)** of live OpenAI `*_oai.txt` baselines (`(5, 47)`, `(5, 49)`, `(6, 40)`, `(6, 41)`, `(6, 42)`, `(6, 44)`, `(7, 29)`). All `7` broken `main` records with `n <= 24` carry exact BigInt $`10^8`$-grid Lean certificates (`lean/certs/Cert_GoS_*.lean`).
- **vs. Merged `main` + All `21` Pending Open PRs (`#11`–`#31`):** **`7` strictly best-known records** staged cleanly in `artifacts/submissions/game_of_sloanes_pr_pack/SubmittedPackings/*_jde.txt`, plus **`17` independent KKT-locked ties** (`|delta| < 1e-8`, including `(6, 48)` tying PR `#31` at $`\sqrt{7}/6`$) and `19` cells superseded by pending PRs `#17`–`#30`.

| `(d, n)` | Live `main` $`\mu`$ | Best Open PR $`\mu`$ (`#`) | New $`\mu`$ (16-digit `.txt`) | Gain vs. `main` | Gain vs. Open PRs | Staged File / Lean Cert |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `(6, 47)` | `0.459248020` | `0.458531347` (`#24`) | **`0.440958552`** | `-1.829e-02` | **`-1.757e-02`** (`-3.83%`) | `SubmittedPackings/6x47_jde.txt` (`Cert_Exact_6x48_Zeta42.lean`) |
| `(6, 46)` | `0.455603170` | `0.455410437` (`#20`) | **`0.440958552`** | `-1.464e-02` | **`-1.445e-02`** (`-3.17%`) | `SubmittedPackings/6x46_jde.txt` (`Cert_Exact_6x48_Zeta42.lean`) |
| `(6, 45)` | `0.451324300` | `0.451126609` (`#17`) | **`0.440958552`** | `-1.037e-02` | **`-1.017e-02`** (`-2.25%`) | `SubmittedPackings/6x45_jde.txt` (`Cert_Exact_6x48_Zeta42.lean`) |
| `(6, 44)` | `0.446430200` | `0.445897111` (`#17`) | **`0.440958552`** | `-5.472e-03` | **`-4.939e-03`** (`-1.11%`) | `SubmittedPackings/6x44_jde.txt` (`Cert_Exact_6x48_Zeta42.lean`) |
| `(6, 49)` | `0.465902610` | `0.465664414` (`#24`) | **`0.463075017`** | `-2.828e-03` | **`-2.589e-03`** (`-0.56%`) | `SubmittedPackings/6x49_jde.txt` (KKT `1.08e-12`) |
| `(7, 21)` | `0.317294870` | `0.317200486` (`#24`) | **`0.317134077`** | `-1.608e-04` | **`-6.641e-05`** | `SubmittedPackings/7x21_jde.txt` (`Cert_GoS_7x21.lean`) |
| `(4, 49)` | `0.646328500` | `0.646319511` (`#19`) | **`0.646319328`** | `-9.172e-06` | **`-1.831e-07`** | `SubmittedPackings/4x49_jde.txt` |

See [`artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md`](../artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md) for the complete 43-record merged-`main` ledger.

---

## 3. Four Newly Isolated 200-Digit PSLQ Minimal Polynomials & Three Exact Tier 1a Algebraic Lean Proofs

| `(d, n)` | Minimal Polynomial $`P(\mu^2) = 0`$ | Exact Form / 12-Digit $`\mu`$ | Exact Algebraic Structure | Tier 1a Lean Cert |
| :---: | :--- | :--- | :--- | :--- |
| `(3, 15)` | $`16t^2 - 9t + 1 = 0`$ | $`\mu = (1+\sqrt{17})/8`$, $`\mu^2 = (9+\sqrt{17})/32`$ | Tight ($`S = 5I_3`$), exact $`\mathbb{Z}[\sqrt{17},\sqrt{2},A,i]`$ | [`Cert_Exact_3x15_Tight.lean`](../lean/certs/Cert_Exact_3x15_Tight.lean) (`[]` axioms) |
| `(4, 9)` | $`5t^2 - 7t + 1 = 0`$ | $`\mu^2 = (7-\sqrt{29})/10`$, `0.401850120426` | 2-distance $`\mathbb{Z}_3\times\mathbb{Z}_2 + \mathbb{Z}_3`$, Heron $`H > 0`$ | [`Cert_Exact_4x9_Algebraic.lean`](../lean/certs/Cert_Exact_4x9_Algebraic.lean) (`[]` axioms) |
| `(4, 12)` | $`81t^3 - 56t^2 + 13t - 1 = 0`$ | Cubic root, `0.427742319978` | Equiangular (`66/66`), $`99t = \lambda^2 - 6\lambda + 27`$ | [`Cert_Exact_4x12_Cubic.lean`](../lean/certs/Cert_Exact_4x12_Cubic.lean) |
| `(7, 10)` | $`3481t^4 - 3036t^3 + 622t^2 - 44t + 1 = 0`$ | Quartic root, `0.221572448328` | Equiangular (`45/45`), $`3+3+1`$ $`S`$-spectrum | [`Cert_MinPoly_7x10.lean`](../lean/certs/Cert_MinPoly_7x10.lean) |
| `(3, 5)` | $`9t^2 - 7t + 1 = 0`$ | $`\mu^2 = (7-\sqrt{13})/18`$, `0.434258545911` | Confirmed non-tight | [`Cert_MinPoly_3x5.lean`](../lean/certs/Cert_MinPoly_3x5.lean) |
| `(4, 6)` | $`28t - 3 = 0`$ | $`\mu^2 = 3/28`$, `0.327326835354` | Confirmed non-tight | [`Cert_MinPoly_4x6.lean`](../lean/certs/Cert_MinPoly_4x6.lean) |
| `(3, 8)` | $`4t - 1 = 0`$ | $`\mu^2 = 1/4`$, `0.5` | Confirmed non-tight | [`Cert_MinPoly_3x8.lean`](../lean/certs/Cert_MinPoly_3x8.lean) |

---

## Repository Structure

```text
complex-projective-frontier/
├── assets/
│   ├── hero-{light,dark}.svg                    # Dual-theme GitHub README hero banner
│   └── frontier-chart-{light,dark}.svg          # Dual-theme GoS dual-baseline & Delsarte chart
├── cuda/cp_packing_sm89.cu                      # Zero-header SMEM FP64 sm_89 CUDA adaptive L-BFGS/BB engine
├── lean/
│   ├── ComplexProjective.lean                   # Core Init-only Lean 4.36.0 theory (Welch, Orthoplex, Lev-2, KKT, designs)
│   ├── ComplexProjectiveCerts.lean              # 5 flagship degree-8 Delsarte-Jacobi Bernstein kernel certs
│   ├── certs/                                   # 4 exact algebraic + 7 BigInt GoS (n<=24) + 7 IVT minpoly certs
│   └── neg/                                     # 7 paired failing negative controls (all rejected rc = 1)
├── src/cp_packing/                              # Core exact verifiers, Clarabel SOCP Farkas KKT, Arb/PSLQ, Pillar III
├── scripts/                                     # Campaign, Delsarte LP, Lean auditor, Pillar III & artifact builders
├── artifacts/
│   ├── baselines/                               # Pinned P61 & GameofSloanes main + 21 open PR snapshots
│   ├── delsarte/                                # 45 degree-<=8 rational Delsarte-Jacobi LP certificates
│   ├── frontier/gos_records/                    # 43 KKT-locked merged-main records & 178-cell exhaustive audit
│   ├── pillar3/                                 # Strictly CPU-only (0 B GPU) MIMO, QST & sparse recovery JSONs
│   └── submissions/                             # Dry-run P61 & 7-file GameofSloanes PR packs (unsubmitted)
├── docs/
│   ├── FRONTIER.md                              # AMUB (6,48), dual-baseline GoS tables, PSLQ minpolys & repo tree
│   ├── PROOFS.md                                # 4-tier epistemic table & 5-stage zero-trust verification details
│   └── BENCHMARKS.md                            # Strictly CPU-only (0 B GPU) MIMO, QST & sparse recovery benchmarks
├── paper/                                       # 9-page CC-BY-4.0 monograph LaTeX source (complex_projective_frontier.tex)
├── tests/test_cp_packing.py                     # Automated unit & solver verification suite (pytest)
├── verify_all.py                                # Single-command zero-trust CPU-only verification gate
├── llms.txt / AGENTS.md                         # Machine discovery card & agent verification invariants
└── SHA256SUMS.txt                               # LF-only cryptographic checksums of all tracked artifacts
```
