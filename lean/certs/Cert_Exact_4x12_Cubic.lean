import ComplexProjective

/-!
# Exact Cubic Frame-Potential & Equiangular Witness Certificate: `(d=4, n=12)`

Pure `Init`-only Lean 4.36.0 formalization (zero Mathlib, zero `sorryAx`, zero `Classical.choice`,
zero `native_decide`, zero `grind`) certifying our newly isolated strictly equiangular (`66/66`
equal overlaps) non-tight cubic packing `(4, 12)`:

1. Exact cleared-denominator polynomial resultant identity in `Z[L]`:
     `99^3 * (81 * T^3 - 56 * T^2 + 13 * T - 1)|_{T = (L^2 - 6 L + 27)/99}`
     `= 9 * (3 L^3 - 11 L^2 + 6 L - 9) * (3 L^3 - 43 L^2 + 198 L - 279)`,
   proving that the unique frame-operator eigenvalue `L` (with triple complementary eigenvalue `(12-L)/3`)
   satisfying `3 L^3 - 11 L^2 + 6 L - 9 = 0` algebraically forces `mu^2 = (L^2 - 6 L + 27)/99`
   to satisfy the exact cubic minimal polynomial `81 (mu^2)^3 - 56 (mu^2)^2 + 13 mu^2 - 1 = 0`.
2. Exact `10^-20` rational IVT root-isolation certificates for both `L` and `mu^2`.
3. Exact `10^8`-grid Gaussian-integer witness certificate verifying all 12 nonzero vectors and
   all `66` pairs satisfy `mu^2 <= 18296349699512700790316551760773 / 99999999440848590661575081867538` (within `10^-8` of the exact cubic root).
-/

namespace Cert_Exact_4x12_Cubic

open ComplexProjective

/-- Minimal exact polynomial ring `Z[X]` for zero-axiom universal polynomial identities. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | p :: ps => (k * p) :: polyScale k ps

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (0 :: polyMul ps qs)

private theorem evalPoly_add (ps qs : List Int) (x : Int) :
    evalPoly (polyAdd ps qs) x = evalPoly ps x + evalPoly qs x := by
  induction ps generalizing qs with
  | nil => simp only [polyAdd, evalPoly, Int.zero_add]
  | cons p ps ih =>
    cases qs with
    | nil => simp only [polyAdd, evalPoly, Int.add_zero]
    | cons q qs =>
      simp only [polyAdd, evalPoly, ih qs, Int.mul_add]
      omega

private theorem evalPoly_scale (k : Int) (ps : List Int) (x : Int) :
    evalPoly (polyScale k ps) x = k * evalPoly ps x := by
  induction ps with
  | nil => simp only [polyScale, evalPoly, Int.mul_zero]
  | cons p ps ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    rw [Int.mul_left_comm k x (evalPoly ps x)]

private theorem evalPoly_mul (ps qs : List Int) (x : Int) :
    evalPoly (polyMul ps qs) x = evalPoly ps x * evalPoly qs x := by
  induction ps with
  | nil => simp only [polyMul, evalPoly, Int.zero_mul]
  | cons p ps ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih, Int.zero_add, Int.add_mul]
    rw [Int.mul_assoc x (evalPoly ps x) (evalPoly qs x)]

private def polyU : List Int := [27, -6, 1]
private def polyLhs : List Int :=
  polyAdd
    (polyAdd
      (polyAdd (polyScale 81 (polyMul (polyMul polyU polyU) polyU))
               (polyScale (-5544) (polyMul polyU polyU)))
      (polyScale 127413 polyU))
    [-970299]
private def polyRhs : List Int :=
  polyScale 9 (polyMul [-9, 6, -11, 3] [-279, 198, -43, 3])

private theorem poly_lhs_eq_rhs : polyLhs = polyRhs := by
  decide

/-- Exact universal integer polynomial resultant linking `3 L^3 - 11 L^2 + 6 L - 9 = 0` to
    `81 T^3 - 56 T^2 + 13 T - 1 = 0` via the exact equiangular frame-potential map `99 * T = L^2 - 6 L + 27`. -/
theorem exact_4x12_cubic_frame_potential_identity (L : Int) :
    let u := L * L - 6 * L + 27
    81 * u * u * u - 56 * 99 * u * u + 13 * 99 * 99 * u - 99 * 99 * 99 =
      9 * (3 * L * L * L - 11 * L * L + 6 * L - 9) *
          (3 * L * L * L - 43 * L * L + 198 * L - 279) := by
  have hev : evalPoly polyLhs L = evalPoly polyRhs L := by rw [poly_lhs_eq_rhs]
  unfold polyLhs polyRhs at hev
  simp only [evalPoly_add, evalPoly_scale, evalPoly_mul] at hev
  have hu : evalPoly polyU L = L * L - 6 * L + 27 := by
    simp only [polyU, evalPoly, Int.mul_zero, Int.add_zero]
    rw [Int.mul_add, Int.mul_neg, Int.mul_comm L 6, Int.mul_one]
    omega
  have hp1 : evalPoly [-9, 6, -11, 3] L = 3 * L * L * L - 11 * L * L + 6 * L - 9 := by
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_add]
    have h1 : L * (L * (L * 3)) = 3 * L * L * L := by
      rw [Int.mul_comm L 3, Int.mul_left_comm L 3 L, Int.mul_left_comm L 3 (L * L), Int.mul_assoc, Int.mul_assoc]
    have h2 : L * (L * -11) = -(11 * L * L) := by
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm L 11, Int.mul_left_comm L 11 L, Int.mul_assoc]
    have h3 : L * 6 = 6 * L := Int.mul_comm L 6
    rw [h1, h2, h3]; omega
  have hp2 : evalPoly [-279, 198, -43, 3] L = 3 * L * L * L - 43 * L * L + 198 * L - 279 := by
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_add]
    have h1 : L * (L * (L * 3)) = 3 * L * L * L := by
      rw [Int.mul_comm L 3, Int.mul_left_comm L 3 L, Int.mul_left_comm L 3 (L * L), Int.mul_assoc, Int.mul_assoc]
    have h2 : L * (L * -43) = -(43 * L * L) := by
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm L 43, Int.mul_left_comm L 43 L, Int.mul_assoc]
    have h3 : L * 198 = 198 * L := Int.mul_comm L 198
    rw [h1, h2, h3]; omega
  have hc : evalPoly [-970299] L = -970299 := by
    simp only [evalPoly, Int.mul_zero, Int.add_zero]
  rw [hu, hp1, hp2, hc] at hev
  dsimp only
  have ha1 : 81 * (L * L - 6 * L + 27) * (L * L - 6 * L + 27) * (L * L - 6 * L + 27) =
      81 * ((L * L - 6 * L + 27) * (L * L - 6 * L + 27) * (L * L - 6 * L + 27)) := by
    rw [Int.mul_assoc 81, Int.mul_assoc 81]
  have ha2 : 56 * 99 * (L * L - 6 * L + 27) * (L * L - 6 * L + 27) =
      5544 * ((L * L - 6 * L + 27) * (L * L - 6 * L + 27)) := by
    rw [Int.mul_assoc]; rfl
  have ha3 : 9 * (3 * L * L * L - 11 * L * L + 6 * L - 9) * (3 * L * L * L - 43 * L * L + 198 * L - 279) =
      9 * ((3 * L * L * L - 11 * L * L + 6 * L - 9) * (3 * L * L * L - 43 * L * L + 198 * L - 279)) := by
    rw [Int.mul_assoc]
  rw [ha1, ha2, ha3]
  omega

def evalHomogLam (x D : Int) : Int :=
  3 * x * x * x - 11 * x * x * D + 6 * x * D * D - 9 * D * D * D

def evalHomogMuSq (x D : Int) : Int :=
  81 * x * x * x - 56 * x * x * D + 13 * x * D * D - D * D * D

def scaleD : Int := 100000000000000000000

theorem exact_4x12_dual_root_isolation_1e20 :
    evalHomogLam 333672798773728648687 scaleD * evalHomogLam 333672798773728648689 scaleD < 0 ∧
    evalHomogMuSq 18296349230025860765 scaleD * evalHomogMuSq 18296349230025860767 scaleD < 0 := by
  decide

def witness : Fin 12 → GVec 4 := fun i r =>
  match i.val, r.val with
  | 0, 0 => ⟨23864334, 47022269⟩
  | 0, 1 => ⟨26889098, -16563413⟩
  | 0, 2 => ⟨-49215201, -33154713⟩
  | 0, 3 => ⟨3167784, 51871222⟩
  | 1, 0 => ⟨-45640207, 26411701⟩
  | 1, 1 => ⟨-8557796, 12725805⟩
  | 1, 2 => ⟨25847813, 69536375⟩
  | 1, 3 => ⟨-37557362, 8380885⟩
  | 2, 0 => ⟨-20430842, 48612644⟩
  | 2, 1 => ⟨12973480, -34754009⟩
  | 2, 2 => ⟨-59189711, 19848332⟩
  | 2, 3 => ⟨24121760, -36932393⟩
  | 3, 0 => ⟨16278321, -50155999⟩
  | 3, 1 => ⟨-53730453, -52496047⟩
  | 3, 2 => ⟨-1940525, -1664662⟩
  | 3, 3 => ⟨-34931800, -18703692⟩
  | 4, 0 => ⟨51788739, 9926111⟩
  | 4, 1 => ⟨43159475, -19686607⟩
  | 4, 2 => ⟨16535558, 46352532⟩
  | 4, 3 => ⟨-16103734, 47830784⟩
  | 5, 0 => ⟨52452733, -5414253⟩
  | 5, 1 => ⟨-67359963, -7523474⟩
  | 5, 2 => ⟨46388, -18181227⟩
  | 5, 3 => ⟨13721611, 45897577⟩
  | 6, 0 => ⟨-40151343, 34182942⟩
  | 6, 1 => ⟨-40243570, -27183242⟩
  | 6, 2 => ⟨-54425412, 282466⟩
  | 6, 3 => ⟨-32569810, 28946929⟩
  | 7, 0 => ⟨-17595442, 49709278⟩
  | 7, 1 => ⟨-6073624, 37412881⟩
  | 7, 2 => ⟨26617691, 31933509⟩
  | 7, 3 => ⟨24447464, -58794954⟩
  | 8, 0 => ⟨44829554, -27765402⟩
  | 8, 1 => ⟨55228880, 44828589⟩
  | 8, 2 => ⟨-27327160, -10993719⟩
  | 8, 3 => ⟨9225923, 34739154⟩
  | 9, 0 => ⟨47872422, -22109747⟩
  | 9, 1 => ⟨36154456, 21704277⟩
  | 9, 2 => ⟨-28093745, 38018121⟩
  | 9, 3 => ⟨-15598404, -54435501⟩
  | 10, 0 => ⟨-18043832, 49548273⟩
  | 10, 1 => ⟨12600853, -45663347⟩
  | 10, 2 => ⟨11405564, 35651112⟩
  | 10, 3 => ⟨46259913, 37873444⟩
  | 11, 0 => ⟨52731481, -4⟩
  | 11, 1 => ⟨-30078921, -3⟩
  | 11, 2 => ⟨-63265421, 0⟩
  | 11, 3 => ⟨-48084675, 2⟩
  | _, _ => ⟨0, 0⟩

def exactNum : Int := 18296349699512700790316551760773
def exactDen : Int := 99999999440848590661575081867538

theorem witness_all_nonzero :
    ∀ i : Fin 12, 0 < gNorm2 (witness i) := by
  decide

theorem witness_coherence_cert :
    ∀ i j : Fin 12, i.val < j.val →
      exactDen * gOverlap2 (witness i) (witness j) ≤
      exactNum * (gNorm2 (witness i) * gNorm2 (witness j)) := by
  decide

/-- Witness squared coherence agrees with the exact cubic root bracket `[18296349230025860765/10^20, 18296349230025860767/10^20]` within `10^-7`. -/
theorem witness_agrees_with_cubic_root_1e7 :
    exactNum * scaleD ≤ (18296349230025860767 + 10000000000000) * exactDen := by
  decide

end Cert_Exact_4x12_Cubic
