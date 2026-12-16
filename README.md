<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Complex Projective Packing Frontier (CP^{d-1}) — 186 Init-Only Lean 4.36.0 Proofs, Exact Z[zeta_42] AMUB, 45 Deg-8 Delsarte LBs &amp; 43 GoS Beats" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/complex-projective-frontier/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/Release-v1.0.0-1a73e8?style=flat-square" alt="Release v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25240563"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25240563-0f9d58?style=flat-square" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/complex-projective-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/complex-projective-frontier/ci.yml?branch=main&amp;style=flat-square&amp;label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%7C_CC0--1.0_%7C_CC--BY--4.0-5f6368?style=flat-square" alt="Hybrid License"></a>
  <a href="https://jordanendres.com/records#complex-projective"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7c3aed?style=flat-square" alt="Showcase"></a>
  <a href="https://jordanendres.com/papers/complex-projective-frontier.pdf"><img src="https://img.shields.io/badge/Preprint-9_pp_PDF-d93025?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`grassmannian-records`](https://github.com/inSeas0n/grassmannian-records) · [`erasure-frames-frontier`](https://github.com/inSeas0n/erasure-frames-frontier) · [`probe-codebook-frontier`](https://github.com/inSeas0n/probe-codebook-frontier) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# Complex Projective Packing Frontier ($`\mathbb{CP}^{d-1}`$)

Formally audited study of optimal line packings in complex projective space $`\mathbb{CP}^{d-1}`$, covering 100% of all `178` open $`d = 3..7, n \le 49`$ `GameofSloanes` cells and all `25` MinMax Arena `P61` cells across four strict epistemic tiers. Pairs `186` pure `Init`-only Lean 4.36.0 theorems (`0 sorryAx`, `0 Classical.choice`), `45` degree-$`\le 8`$ Delsarte–Jacobi lower-bound sharpenings, an exact $`\mathbb{Z}[\zeta_{42}]`$ `(6, 48)` Gauss-sum AMUB, `43` KKT-locked beats vs. merged `main` (`7` beating all `21` pending open PRs), and strictly CPU-only MIMO/QST/sparse recovery benchmarks.

| Domain / Deliverable | Epistemic Tier | Verified Scope & Headline Result | Primary Artifact |
| :--- | :--- | :--- | :--- |
| **Unconditional Lean 4.36.0** | `LEAN_KERNEL` (Tier 1a) | **186** public theorems across 20 `Init`-only files + **7/7** failing neg controls | [`lean/ComplexProjective.lean`](lean/ComplexProjective.lean) |
| **Flagship Algebraic Certs** | `EXACT_ALGEBRAIC` (Tier 1a) | Exact `(6, 48)` $`\mathbb{Z}[\zeta_{42}]`$ AMUB ($`\sqrt{7}/6`$), `[]`-axiom `(3, 15)` & `(4, 9)`, cubic `(4, 12)` | [`lean/certs/Cert_Exact_6x48_Zeta42.lean`](lean/certs/Cert_Exact_6x48_Zeta42.lean) |
| **Deg-8 Delsarte–Jacobi LBs** | `EXACT_ALGEBRAIC` (Tier 1b) | **45** post-Orthoplex lower bounds sharpened by up to **`+0.071116`** on `(3, 39)` | [`lean/ComplexProjectiveCerts.lean`](lean/ComplexProjectiveCerts.lean) |
| **Dual-Baseline GoS Audit** | `KKT_LOCKED` (Tier 2) | **43** KKT beats vs. merged `main` (`7/7` OpenAI); **7** beat all 21 open PRs (`+17` ties) | [`artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md`](artifacts/submissions/game_of_sloanes_pr_pack/PR_SUMMARY.md) |
| **200-Digit PSLQ MinPolys** | `KKT_LOCKED` (Tier 2) | **4** new minimal polynomials (`(3, 15)`, `(4, 9)`, `(4, 12)`, `(7, 10)`) + **3** confirmed | [`docs/FRONTIER.md`](docs/FRONTIER.md) |
| **MIMO / QST / Sparse Bench** | `EMPIRICAL_BENCH` (Tier 3) | Strictly `0 B` GPU (`n_boot=5,000`): `2.6×` QST phase reversal; `3/3` neg controls `p=0.0002` | [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/frontier-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/frontier-chart-light.svg">
    <img alt="Complex Projective Frontier (CP^{d-1}) GameofSloanes Dual-Baseline Audit and Delsarte Bounds" src="assets/frontier-chart-light.svg" width="100%">
  </picture>
</p>

---

## 60-Second CPU Verification

Run all five zero-trust read-only verification gates strictly CPU-only (`0 B` GPU: 20-file / 186-theorem Lean 4.36.0 + 7 negative controls, `ruff`/`ty`/`pytest`, BigInt `P61` & dual-baseline `GameofSloanes` packs, 45 Delsarte certs, Pillar III checks, and LF `SHA256SUMS.txt`):

```bash
CUDA_VISIBLE_DEVICES=-1 uv run --no-sync python verify_all.py --skip-pdf
# Drop --skip-pdf when tectonic is installed to also verify the 0-warning 9-page monograph build.
```

---

## Deep-Dive Documentation & Citation

- **Exact `(6, 48)` AMUB, Dual-Baseline `GameofSloanes` Tables, PSLQ MinPolys & Repo Tree:** [`docs/FRONTIER.md`](docs/FRONTIER.md)
- **4-Tier Epistemic Audit Matrix & 5-Stage Zero-Trust Verification Guide:** [`docs/PROOFS.md`](docs/PROOFS.md)
- **Pillar III Strictly CPU-Only (`0 B` GPU) MIMO, QST & Sparse Recovery Benchmarks:** [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md)
- **Machine Index & Agent Invariants:** [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt)
- **Monograph (`CC-BY-4.0`):** [`paper/complex_projective_frontier.tex`](paper/complex_projective_frontier.tex) · [9-page Open-Access PDF (`jordanendres.com`)](https://jordanendres.com/papers/complex-projective-frontier.pdf)

<details>
<summary>BibTeX Citation (v1.0.0 · Zenodo DOI 10.5281/zenodo.25240563)</summary>

```bibtex
@software{endres2026complexprojective,
  author       = {Jordan D. Endres},
  title        = {Complex Projective Packing Frontier: Constructive Lean 4 Bounds, Cyclotomic Gauss-Sum AMUBs, Degree-8 Delsarte-Jacobi Certificates, and Physical MIMO/QST/Sparse Recovery},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25240563},
  url          = {https://doi.org/10.5281/zenodo.25240563}
}
```

</details>

- **Author & Archival Identity:** Jordan D. Endres (`Independent Researcher`, [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com)) · Concept DOI [`10.5281/zenodo.25240562`](https://doi.org/10.5281/zenodo.25240562) · Dry-run packets staged locally (`external_submission_executed: false`, `external_pr_uploaded: false`)
- **Hybrid Licensing:** Source code & Lean proofs — **MIT** ([`LICENSE`](LICENSE)) · Coordinates, datasets & witnesses — **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)) · Monograph (`paper/`) & docs (`docs/`) — **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0))

---

*AI Assistance Disclosure: Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
