import ComplexProjective
import ComplexProjectiveCerts

/-! Negative Control 7: Tampering one piecewise Bernstein coefficient in `(3, 14)` to `+1`
    must be rejected by `checkPiecewiseBernstein` in the Lean kernel. -/

open ComplexProjective ComplexProjectiveCerts

def tamperedPieces_3_14 : List (Int × Int × List Int) :=
  match delsartePieces_3_14 with
  | (a, b, _ :: rest) :: tl => (a, b, (1 : Int) :: rest) :: tl
  | xs => xs

theorem neg_delsarte_tamper_positive_bernstein :
    checkPiecewiseBernstein delsarteF_3_14 0 4662912 tamperedPieces_3_14 = true := by
  decide
