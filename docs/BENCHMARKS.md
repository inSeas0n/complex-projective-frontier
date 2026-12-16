# Pillar III — Strictly CPU-Only Physical MIMO, QST & Sparse Recovery Benchmarks (`complex-projective-frontier`)

Offloaded Pillar III physical application benchmarks companion to [`../README.md`](../README.md). All three suites execute strictly CPU-only (`CUDA_VISIBLE_DEVICES=-1`, `0 B` GPU VRAM) with paired cluster bootstrap (`n_boot = 5,000`, `500` clusters), verified by [`verify_all.py`](../verify_all.py) against [`artifacts/pillar3/pillar3_summary.json`](../artifacts/pillar3/pillar3_summary.json).

---

## Suite 1 — Non-Coherent MIMO & Beamforming

- `cp_opt` complex projective packings significantly outperform DFT subspaces, real $`\mathrm{Gr}(1, d)`$, Haar random, and degenerate-cone codebooks at moderate/high SNR.
- Representative benchmark: `(3, 16)` Rician channel ($`N_r = 2`$, `20 dB` SNR) achieves Symbol Error Rate (SER) **`0.0085`** vs. DFT **`0.0126`** (`p = 0.0002`) and real `Gr(1, 3)` **`0.0139`** (`p = 0.0002`).

---

## Suite 2 — Physical Finite-Shot Quantum State Tomography (Conic-Weighted LP / No-Click POVM)

- Evaluated with whitening strictly banned to enforce physical POVM admissibility (`0.0%` wasted shots via Conic-Weighted LP):
  - **Dimension $`d = 3`$ Advantage:** Overcomplete Conic-Weighted KKT-locked packings `(3, 16)`, `(3, 24)`, and `(3, 32)` achieve `0.0%` wasted shots and reduce finite-shot quantum infidelity strictly below exact 2-designs (Hesse SIC `(3, 9)` and 4-MUB `(3, 12)`).
  - **Honest $`2.6\times`$ Dimension-Dependent Phase Reversal at `(4, 32)`:** At `(4, 32)`, non-tight conic-weight imbalance flips the finite-shot infidelity advantage back to exact 2-designs (5-MUB), exposing a genuine dimension-dependent phase boundary rather than a universal overcomplete dominance claim.

---

## Suite 3 — Complex $`k`$-Sparse Recovery (OMP + Clarabel BPDN)

- **Orthogonal Matching Pursuit (OMP):** Low-coherence `cp_opt` dictionaries deliver strong exact-support recovery gains at $`k = 2, 3`$ (e.g., `(4, 24)` $`k = 2`$: **`53.2%`** vs. DFT **`35.8%`**; `(6, 24)` $`k = 3`$: **`66.0%`** vs. DFT **`51.6%`**).
- **Basis Pursuit Denoising (Clarabel $`\ell_1`$ BPDN):** Average-case $`\ell_1`$ BPDN beyond the Welch threshold exhibits Gram-spectrum sensitivity rather than monotonic worst-case coherence $`\mu`$-dependence (reported transparently alongside OMP).

---

## Negative-Control Verification Gate

- Across all three suites (MIMO, QST, Sparse Recovery), adversarial degenerate-cone codebooks are rejected at **`p = 0.0002 < 0.001`** (`all_negative_controls_passed_p_lt_001: true`, `gpu_bytes_used: 0`).
