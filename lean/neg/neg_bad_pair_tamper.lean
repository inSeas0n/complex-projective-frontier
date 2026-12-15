import ComplexProjective
import ComplexProjectiveCerts

/-! Negative Control 5: Tampering a single coordinate of the Hoggar-64 fiducial (`(1+i) -> (1+0i)`)
    breaks equiangularty (`gOverlap2 = 4`). Must fail kernel verification via `decide`. -/

open ComplexProjective ComplexProjectiveCerts

def tamperedHoggarFid : GVec 8 := fun k =>
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 0⟩
  | 2 => ⟨1, 0⟩
  | 3 => ⟨0, 0⟩
  | 4 => ⟨1, 0⟩
  | 5 => ⟨0, 0⟩
  | 6 => ⟨0, 0⟩
  | _ => ⟨0, 1⟩

theorem neg_bad_pair_tamper :
    ∀ r : Fin 64, r.val ≠ 0 → gOverlap2 tamperedHoggarFid (pauli3 r tamperedHoggarFid) = 4 := by
  decide
