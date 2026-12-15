import ComplexProjective

/-! Negative Control 4: Attempting to cheat equal-norm hypothesis in `complex_welch_bound`
    with non-unit-norm vectors (`gNorm2 (Z 0) = 1`, `gNorm2 (Z 1) = 2`). Must fail kernel verification. -/

open ComplexProjective

def badNonUnitVecs : Fin 2 → GVec 2 := fun i k =>
  match i.val, k.val with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨1, 0⟩
  | _, _ => ⟨0, 0⟩

theorem neg_non_unit_norm_cheat :
    ∀ i : Fin 2, gNorm2 (badNonUnitVecs i) = 1 := by
  decide
