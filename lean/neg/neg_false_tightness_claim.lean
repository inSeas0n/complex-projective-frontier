import ComplexProjective

/-! Negative Control 6: False tightness claim asserting `(3, 5)` satisfies `2 + s13 = 5`
    with `s13^2 = 13` (tight frame operator `S = (5/3) I_3`). Must fail kernel verification. -/

open ComplexProjective

theorem neg_false_tightness_claim (s13 : Int) (hs13 : s13 * s13 = 13) :
    2 + s13 = 5 := by
  have h := (witness_3_5_exact_kkt_and_nontight s13 hs13).2.2.2.2.2
  omega
