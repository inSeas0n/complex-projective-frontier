import ComplexProjective

/-! Negative Control 1: Attempting to assert a strictly tighter Welch inequality
    `(n - d) * N0^2 + 1 <= d * (n - 1) * Tmax` (violated by tight Complex ETFs / SIC-POVMs).
    Must fail kernel verification. -/

open ComplexProjective

theorem neg_welch_below_bound {d n : Nat} (hd : 2 ≤ d) (hn : 1 ≤ n) {N0 Tmax : Int}
    (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    ((n : Int) - (d : Int)) * (N0 * N0) + 1 ≤ (d : Int) * ((n : Int) - 1) * Tmax := by
  have hw := complex_welch_bound hd hn Z hnorm hcoh
  omega
