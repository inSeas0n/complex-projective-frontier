import ComplexProjective
import ComplexProjectiveCerts

/-!
  certs.NonVacuity — Concrete Pure-Init Non-Vacuity Inhabitants for ComplexProjective.
  Demonstrates that the hypotheses of `complex_welch_bound` and `complex_orthoplex_bound`
  are inhabited by explicit constructive `GVec` packings (`<= {propext, Quot.sound}`,
  `0 Classical.choice`, `0 sorryAx`).
-/

namespace ComplexProjectiveCerts.NonVacuity

open ComplexProjective
open ComplexProjectiveCerts

/-- Concrete standard orthonormal basis witness in `Z[i]^2` (`gNorm2 = 1`, `gOverlap2 = 0`). -/
def validBasis2 : Fin 2 → GVec 2
  | ⟨0, _⟩ => fun r => if r.val = 0 then GInt.one else GInt.zero
  | ⟨1, _⟩ => fun r => if r.val = 1 then GInt.one else GInt.zero

theorem nonvacuous_welch_basis2 :
    2 ≤ (2 : Nat) ∧ 1 ≤ (2 : Nat) ∧
    (∀ i : Fin 2, gNorm2 (validBasis2 i) = 1) ∧
    (∀ i j : Fin 2, i ≠ j → gOverlap2 (validBasis2 i) (validBasis2 j) ≤ 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hne
    match i, hi, j, hj with
    | 0, _, 0, _ => exact absurd rfl hne
    | 1, _, 1, _ => exact absurd rfl hne
    | 0, _, 1, _ => exact Int.le_refl 0
    | 1, _, 0, _ => exact Int.le_refl 0

theorem nonvacuous_orthoplex_mub4_20 :
    2 ≤ (4 : Nat) ∧ 4 * 4 < (20 : Nat) ∧
    (∀ i : Fin 20, gNorm2 (mub4_20 i) = 4) ∧
    (∀ i j : Fin 20, i ≠ j → gOverlap2 (mub4_20 i) (mub4_20 j) ≤ 4) := by
  rcases mub_4_20_orthoplex_sharp with ⟨hnorm, hcoh, _, _⟩
  exact ⟨by decide, by decide, hnorm, hcoh⟩

/-- info: 'ComplexProjectiveCerts.NonVacuity.nonvacuous_welch_basis2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.NonVacuity.nonvacuous_welch_basis2

/-- info: 'ComplexProjectiveCerts.NonVacuity.nonvacuous_orthoplex_mub4_20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.NonVacuity.nonvacuous_orthoplex_mub4_20

end ComplexProjectiveCerts.NonVacuity
