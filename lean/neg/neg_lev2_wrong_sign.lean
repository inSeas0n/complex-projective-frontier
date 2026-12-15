import ComplexProjective

/-! Negative Control 2: Attempting to claim `(3, 14)` achieves `mu^2 = 1/3` (which passes Orthoplex
    but strictly violates `complex_levenshtein2_bound` `mu^2 >= 4/11`). Must fail kernel verification. -/

open ComplexProjective

theorem neg_lev2_wrong_sign :
    ((2 * (14 : Int) - 3 * (3 + 1)) * 3 ≤ (3 + 1) * (14 - 3) * 1) := by
  omega
