import ComplexProjective

/-! Negative Control 3: Attempting to claim `(3, 10)` (`n > d^2`) achieves `mu^2 = 3/10 < 1/3`
    (passes Welch `7/27 < 3/10` but violates `complex_orthoplex_bound`). Must fail kernel verification. -/

open ComplexProjective

theorem neg_orthoplex_n_gt_d2 :
    (10 : Int) * 10 ≤ 3 * 30 := by
  omega
