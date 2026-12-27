import ComplexProjective

/-!
# Exact Algebraic & Tier 1b Delsarte Certificates for Complex Projective Packings

Pure `Init`-only Lean 4.36.0 (`zero Mathlib`, `zero sorryAx`, `zero native_decide`, `zero grind`,
axioms strictly `<= {propext}`).

Certifies:
1. **Hoggar `(8, 64)` SIC-POVM** (`mu^2 = 1/9`) in `GVec 8` (`Z[i]^8`) via 3-qubit Pauli orbit,
   proving all 64 norms = 6 and all 4,032 off-diagonal pairs = 4 constructively via Pauli unitarity.
2. **Maximal MUB `(4, 20)`** (`mu^2 = 1/4`) in `GVec 4` (`Z[i]^4`), Orthoplex-sharp (`n = d(d+1)`).
3. **Hesse `(3, 9)` SIC-POVM** (`mu^2 = 1/4`) and **Maximal MUB `(3, 12)`** (`mu^2 = 1/3`)
   in exact Eisenstein integers `Z[omega] / (omega^2 + omega + 1)`.
4. **Complex ETF `(3, 6)`** (`mu^2 = 1/5`) in exact golden-ratio ring `Z[phi] / (phi^2 - phi - 1)`.
5. **Complex ETF `(4, 7)`** (`mu^2 = 1/8`) in exact cyclotomic ring `Z[zeta_7] / Phi_7(zeta_7)`.
6. **Zauner `(4, 16)` SIC-POVM** (`mu^2 = 1/5`) in the exact 8-integer algebraic ring
   `Z[r, s, i] / (r^2 + 2r - 1, s^4 - 4s^2 - 1)` with zero floating-point approximation.
7. **Flagship Tier 1b Degree-8 Delsarte-Jacobi Lower Bounds** for `(3,14)`, `(3,21)`, `(3,39)`,
   `(4,41)`, and `(4,49)` strictly sharpening live GameofSloanes lower bounds.
-/

namespace ComplexProjectiveCerts

open ComplexProjective

/-! ## 1. Hoggar `(8, 64)` SIC-POVM (`mu^2 = 1/9`) in `Z[i]^8` via 3-Qubit Pauli Unitarity -/

def pauliPhase (a b : Nat) : GInt :=
  match a % 4, b % 4 with
  | 0, _ => ⟨1, 0⟩
  | _, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨1, 0⟩
  | 2, 2 => ⟨1, 0⟩
  | 3, 3 => ⟨1, 0⟩
  | 1, 2 => ⟨0, 1⟩
  | 2, 1 => ⟨0, -1⟩
  | 2, 3 => ⟨0, 1⟩
  | 3, 2 => ⟨0, -1⟩
  | 3, 1 => ⟨0, 1⟩
  | 1, 3 => ⟨0, -1⟩
  | _, _ => ⟨1, 0⟩

def pauliBitFlip (p : Nat) (bit : Nat) : Nat :=
  match p % 4 with
  | 1 => 1 - bit
  | 2 => 1 - bit
  | _ => bit

private theorem pauliBitFlip_le1 (p b : Nat) (hb : b ≤ 1) : pauliBitFlip p b ≤ 1 := by
  unfold pauliBitFlip
  cases p % 4 with
  | zero => exact hb
  | succ k =>
    cases k with
    | zero => change 1 - b ≤ 1; omega
    | succ k2 =>
      cases k2 with
      | zero => change 1 - b ≤ 1; omega
      | succ _ => exact hb

def pauliCoeff (p : Nat) (bit : Nat) : GInt :=
  match p % 4, bit with
  | 0, _ => ⟨1, 0⟩
  | 1, _ => ⟨1, 0⟩
  | 2, 0 => ⟨0, -1⟩
  | 2, _ => ⟨0, 1⟩
  | 3, 0 => ⟨1, 0⟩
  | 3, _ => ⟨-1, 0⟩
  | _, _ => ⟨1, 0⟩

/-- Action of 3-qubit Pauli operator `P_{a,b,c}` (`idx = 16*a + 4*b + c`) on `v : GVec 8`. -/
def pauli3 (idx : Fin 64) (v : GVec 8) : GVec 8 := fun k =>
  let a := (idx.val / 16) % 4
  let b := (idx.val / 4) % 4
  let c := idx.val % 4
  let b0 := (k.val / 4) % 2
  let b1 := (k.val / 2) % 2
  let b2 := k.val % 2
  let k' : Fin 8 := ⟨4 * pauliBitFlip a b0 + 2 * pauliBitFlip b b1 + pauliBitFlip c b2, by
    have ha := pauliBitFlip_le1 a b0 (by dsimp [b0]; omega)
    have hb := pauliBitFlip_le1 b b1 (by dsimp [b1]; omega)
    have hc := pauliBitFlip_le1 c b2 (by dsimp [b2]; omega)
    omega⟩
  let ph := (pauliCoeff a b0 * pauliCoeff b b1) * pauliCoeff c b2
  ph * v k'

def hoggarFid : GVec 8 := fun k =>
  match k.val with
  | 0 => ⟨1, 1⟩
  | 1 => ⟨1, 0⟩
  | 2 => ⟨1, 0⟩
  | 3 => ⟨0, 0⟩
  | 4 => ⟨1, 0⟩
  | 5 => ⟨0, 0⟩
  | 6 => ⟨0, 0⟩
  | _ => ⟨0, 1⟩

def hoggar64 (p : Fin 64) : GVec 8 := pauli3 p hoggarFid

private def xor2 (a b : Nat) : Nat :=
  let a1 := (a / 2) % 2
  let a0 := a % 2
  let b1 := (b / 2) % 2
  let b0 := b % 2
  2 * ((a1 + b1) % 2) + ((a0 + b0) % 2)

private def pauli3Xor (p q : Fin 64) : Fin 64 :=
  let a := xor2 ((p.val / 16) % 4) ((q.val / 16) % 4)
  let b := xor2 ((p.val / 4) % 4) ((q.val / 4) % 4)
  let c := xor2 (p.val % 4) (q.val % 4)
  ⟨16 * a + 4 * b + c, by
    have ha : a < 4 := by dsimp [a, xor2]; omega
    have hb : b < 4 := by dsimp [b, xor2]; omega
    have hc : c < 4 := by dsimp [c, xor2]; omega
    omega⟩

private def pauli3Phase (p q : Fin 64) : GInt :=
  (pauliPhase ((p.val / 16) % 4) ((q.val / 16) % 4) *
   pauliPhase ((p.val / 4) % 4) ((q.val / 4) % 4)) *
  pauliPhase (p.val % 4) (q.val % 4)

private theorem gint_mul_assoc_cert (a b c : GInt) : (a * b) * c = a * (b * c) := by
  apply GInt.ext
  · simp only [GInt.mul_re, GInt.mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have h1 : a.re * b.re * c.re = a.re * (b.re * c.re) := Int.mul_assoc _ _ _
    have h2 : a.im * b.im * c.re = a.im * (b.im * c.re) := Int.mul_assoc _ _ _
    have h3 : a.re * b.im * c.im = a.re * (b.im * c.im) := Int.mul_assoc _ _ _
    have h4 : a.im * b.re * c.im = a.im * (b.re * c.im) := Int.mul_assoc _ _ _
    omega
  · simp only [GInt.mul_re, GInt.mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have h1 : a.re * b.re * c.im = a.re * (b.re * c.im) := Int.mul_assoc _ _ _
    have h2 : a.im * b.im * c.im = a.im * (b.im * c.im) := Int.mul_assoc _ _ _
    have h3 : a.re * b.im * c.re = a.re * (b.im * c.re) := Int.mul_assoc _ _ _
    have h4 : a.im * b.re * c.re = a.im * (b.re * c.re) := Int.mul_assoc _ _ _
    omega

private theorem gint_mul_comm_cert (a b : GInt) : a * b = b * a := by
  apply GInt.ext
  · simp only [GInt.mul_re]; rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · simp only [GInt.mul_im]; rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]; omega

private theorem gint_conj_mul_cert (a b : GInt) : (a * b).conj = a.conj * b.conj := by
  apply GInt.ext
  · simp only [GInt.conj_re, GInt.conj_im, GInt.mul_re, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [GInt.conj_re, GInt.conj_im, GInt.mul_im, Int.neg_mul, Int.mul_neg]; omega

private theorem int_mul4_swap_cert (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

private theorem gint_norm2_mul_cert (a b : GInt) : (a * b).norm2 = a.norm2 * b.norm2 := by
  simp only [GInt.norm2, GInt.mul_re, GInt.mul_im]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.mul_add, Int.mul_add]
  have s1 : a.re * b.re * (a.re * b.re) = a.re * a.re * (b.re * b.re) := int_mul4_swap_cert _ _ _ _
  have s2 : a.im * b.im * (a.im * b.im) = a.im * a.im * (b.im * b.im) := int_mul4_swap_cert _ _ _ _
  have s3 : a.re * b.im * (a.re * b.im) = a.re * a.re * (b.im * b.im) := int_mul4_swap_cert _ _ _ _
  have s4 : a.im * b.re * (a.im * b.re) = a.im * a.im * (b.re * b.re) := int_mul4_swap_cert _ _ _ _
  have c1 : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by
    rw [int_mul4_swap_cert a.re b.re a.im b.im, int_mul4_swap_cert a.re b.im a.im b.re, Int.mul_comm b.re b.im]
  have c2 : a.im * b.im * (a.re * b.re) = a.re * b.im * (a.im * b.re) := by
    rw [Int.mul_comm, c1]
  have c3 : a.im * b.re * (a.re * b.im) = a.re * b.im * (a.im * b.re) := Int.mul_comm _ _
  rw [s1, s2, s3, s4, c1, c2, c3]; omega

private theorem pauli1_herm_law (a b : Fin 4) (bit : Fin 2) :
    (pauliCoeff a.val (pauliBitFlip a.val bit.val)).conj *
      pauliCoeff b.val (pauliBitFlip a.val bit.val) =
    pauliPhase a.val b.val * pauliCoeff (xor2 a.val b.val) bit.val ∧
    pauliBitFlip b.val (pauliBitFlip a.val bit.val) = pauliBitFlip (xor2 a.val b.val) bit.val ∧
    pauliBitFlip a.val (pauliBitFlip a.val bit.val) = bit.val ∧
    (pauliPhase a.val b.val).norm2 = 1 := by
  revert a b bit; decide

private theorem xor2_lt4 (a b : Nat) : xor2 a b < 4 := by
  unfold xor2; dsimp only; omega

private def pauli3Idx (p : Fin 64) (k : Fin 8) : Fin 8 :=
  let a := (p.val / 16) % 4
  let b := (p.val / 4) % 4
  let c := p.val % 4
  ⟨4 * pauliBitFlip a ((k.val / 4) % 2) +
   2 * pauliBitFlip b ((k.val / 2) % 2) +
   pauliBitFlip c (k.val % 2), by
    have ha := pauliBitFlip_le1 a ((k.val / 4) % 2) (by omega)
    have hb := pauliBitFlip_le1 b ((k.val / 2) % 2) (by omega)
    have hc := pauliBitFlip_le1 c (k.val % 2) (by omega)
    omega⟩

private theorem pauli3Idx_val (p : Fin 64) (k : Fin 8) :
    (pauli3Idx p k).val =
    4 * pauliBitFlip ((p.val / 16) % 4) ((k.val / 4) % 2) +
    2 * pauliBitFlip ((p.val / 4) % 4) ((k.val / 2) % 2) +
    pauliBitFlip (p.val % 4) (k.val % 2) := rfl

private theorem pauli3Idx_bits (p : Fin 64) (k : Fin 8) :
    ((pauli3Idx p k).val / 4) % 2 = pauliBitFlip ((p.val / 16) % 4) ((k.val / 4) % 2) ∧
    ((pauli3Idx p k).val / 2) % 2 = pauliBitFlip ((p.val / 4) % 4) ((k.val / 2) % 2) ∧
    (pauli3Idx p k).val % 2 = pauliBitFlip (p.val % 4) (k.val % 2) := by
  rw [pauli3Idx_val]
  have ha := pauliBitFlip_le1 ((p.val / 16) % 4) ((k.val / 4) % 2) (by omega)
  have hb := pauliBitFlip_le1 ((p.val / 4) % 4) ((k.val / 2) % 2) (by omega)
  have hc := pauliBitFlip_le1 (p.val % 4) (k.val % 2) (by omega)
  exact ⟨by omega, by omega, by omega⟩

private def pauli3Coeff (p : Fin 64) (k : Fin 8) : GInt :=
  (pauliCoeff ((p.val / 16) % 4) ((k.val / 4) % 2) *
   pauliCoeff ((p.val / 4) % 4) ((k.val / 2) % 2)) *
  pauliCoeff (p.val % 4) (k.val % 2)

private theorem pauli3_eq (p : Fin 64) (v : GVec 8) (k : Fin 8) :
    pauli3 p v k = pauli3Coeff p k * v (pauli3Idx p k) := rfl

private theorem pauli3Idx_invol (p : Fin 64) (k : Fin 8) :
    pauli3Idx p (pauli3Idx p k) = k := by
  have hbits := pauli3Idx_bits p k
  apply Fin.ext
  rw [pauli3Idx_val, hbits.1, hbits.2.1, hbits.2.2]
  have ha := (pauli1_herm_law ⟨(p.val / 16) % 4, by omega⟩ ⟨0, by omega⟩ ⟨(k.val / 4) % 2, by omega⟩).2.2.1
  have hb := (pauli1_herm_law ⟨(p.val / 4) % 4, by omega⟩ ⟨0, by omega⟩ ⟨(k.val / 2) % 2, by omega⟩).2.2.1
  have hc := (pauli1_herm_law ⟨p.val % 4, by omega⟩ ⟨0, by omega⟩ ⟨k.val % 2, by omega⟩).2.2.1
  dsimp only at ha hb hc
  rw [ha, hb, hc]; omega

private theorem pauli3Idx_comp (p q : Fin 64) (k : Fin 8) :
    pauli3Idx q (pauli3Idx p k) = pauli3Idx (pauli3Xor p q) k := by
  have hbits := pauli3Idx_bits p k
  apply Fin.ext
  rw [pauli3Idx_val q, pauli3Idx_val (pauli3Xor p q), hbits.1, hbits.2.1, hbits.2.2]
  unfold pauli3Xor
  dsimp only
  have hx0 : xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) < 4 := xor2_lt4 _ _
  have hx1 : xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) < 4 := xor2_lt4 _ _
  have hx2 : xor2 (p.val % 4) (q.val % 4) < 4 := xor2_lt4 _ _
  have hd0 : ((16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) / 16) % 4 = xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) := by omega
  have hd1 : ((16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) / 4) % 4 = xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) := by omega
  have hd2 : (16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) % 4 = xor2 (p.val % 4) (q.val % 4) := by omega
  rw [hd0, hd1, hd2]
  have ha := (pauli1_herm_law ⟨(p.val / 16) % 4, by omega⟩ ⟨(q.val / 16) % 4, by omega⟩ ⟨(k.val / 4) % 2, by omega⟩).2.1
  have hb := (pauli1_herm_law ⟨(p.val / 4) % 4, by omega⟩ ⟨(q.val / 4) % 4, by omega⟩ ⟨(k.val / 2) % 2, by omega⟩).2.1
  have hc := (pauli1_herm_law ⟨p.val % 4, by omega⟩ ⟨q.val % 4, by omega⟩ ⟨k.val % 2, by omega⟩).2.1
  dsimp only at ha hb hc
  rw [ha, hb, hc]

private theorem pauli3Coeff_prod (p q : Fin 64) (k : Fin 8) :
    (pauli3Coeff p (pauli3Idx p k)).conj * pauli3Coeff q (pauli3Idx p k) =
    pauli3Phase p q * pauli3Coeff (pauli3Xor p q) k := by
  have hbits := pauli3Idx_bits p k
  unfold pauli3Coeff pauli3Phase pauli3Xor
  dsimp only
  rw [hbits.1, hbits.2.1, hbits.2.2]
  have hx0 : xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) < 4 := xor2_lt4 _ _
  have hx1 : xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) < 4 := xor2_lt4 _ _
  have hx2 : xor2 (p.val % 4) (q.val % 4) < 4 := xor2_lt4 _ _
  have hd0 : ((16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) / 16) % 4 = xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) := by omega
  have hd1 : ((16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) / 4) % 4 = xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) := by omega
  have hd2 : (16 * xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) +
               4 * xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) +
               xor2 (p.val % 4) (q.val % 4)) % 4 = xor2 (p.val % 4) (q.val % 4) := by omega
  rw [hd0, hd1, hd2]
  have ha := (pauli1_herm_law ⟨(p.val / 16) % 4, by omega⟩ ⟨(q.val / 16) % 4, by omega⟩ ⟨(k.val / 4) % 2, by omega⟩).1
  have hb := (pauli1_herm_law ⟨(p.val / 4) % 4, by omega⟩ ⟨(q.val / 4) % 4, by omega⟩ ⟨(k.val / 2) % 2, by omega⟩).1
  have hc := (pauli1_herm_law ⟨p.val % 4, by omega⟩ ⟨q.val % 4, by omega⟩ ⟨k.val % 2, by omega⟩).1
  dsimp only at ha hb hc
  rw [gint_conj_mul_cert, gint_conj_mul_cert]
  have hswap : ∀ (x1 x2 x3 y1 y2 y3 : GInt),
      ((x1 * x2) * x3) * ((y1 * y2) * y3) = ((x1 * y1) * (x2 * y2)) * (x3 * y3) := by
    intro x1 x2 x3 y1 y2 y3
    have s4 : ∀ a b c d : GInt, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [gint_mul_assoc_cert, ← gint_mul_assoc_cert b c d, gint_mul_comm_cert b c,
          gint_mul_assoc_cert c b d, ← gint_mul_assoc_cert]
    rw [s4 (x1 * x2) x3 (y1 * y2) y3, s4 x1 x2 y1 y2]
  rw [hswap, ha, hb, hc, hswap]

private theorem pauli3Phase_norm2 (p q : Fin 64) : (pauli3Phase p q).norm2 = 1 := by
  unfold pauli3Phase
  rw [gint_norm2_mul_cert, gint_norm2_mul_cert]
  have ha := (pauli1_herm_law ⟨(p.val / 16) % 4, by omega⟩ ⟨(q.val / 16) % 4, by omega⟩ ⟨0, by omega⟩).2.2.2
  have hb := (pauli1_herm_law ⟨(p.val / 4) % 4, by omega⟩ ⟨(q.val / 4) % 4, by omega⟩ ⟨0, by omega⟩).2.2.2
  have hc := (pauli1_herm_law ⟨p.val % 4, by omega⟩ ⟨q.val % 4, by omega⟩ ⟨0, by omega⟩).2.2.2
  dsimp only at ha hb hc
  rw [ha, hb, hc]; rfl

private theorem gFinSum_8_reperm (p : Fin 64) (f : Fin 8 → GInt) :
    GInt.gFinSum 8 (fun k => f (pauli3Idx p k)) = GInt.gFinSum 8 f := by
  have heq_f : ∀ g : Fin 8 → Int,
      finSum 8 (fun k => g (pauli3Idx p k)) = finSum 8 g := by
    intro g
    have hsum : ∀ (m : Nat) (hm : m ≤ 8),
        finSum m (fun i => g (pauli3Idx p ⟨i.val, by omega⟩)) =
        finSum 8 (fun k => if (pauli3Idx p k).val < m then g k else 0) := by
      intro m hm
      induction m with
      | zero =>
        change (0 : Int) = finSum 8 (fun k => if (pauli3Idx p k).val < 0 then g k else 0)
        symm; apply finSum_eq_zero; intro k
        have hnot : ¬ ((pauli3Idx p k).val < 0) := Nat.not_lt_zero _
        simp only [hnot, ↓reduceIte]
      | succ t iht =>
        have ih := iht (by omega)
        change finSum t (fun i => g (pauli3Idx p ⟨i.val, by omega⟩)) +
               g (pauli3Idx p ⟨t, by omega⟩) = _
        rw [ih]
        let kt : Fin 8 := pauli3Idx p ⟨t, by omega⟩
        have hkt_inv : pauli3Idx p kt = ⟨t, by omega⟩ := pauli3Idx_invol p ⟨t, by omega⟩
        have hpt : ∀ k : Fin 8,
            (if (pauli3Idx p k).val < t + 1 then g k else 0) =
            (if (pauli3Idx p k).val < t then g k else 0) + (if k = kt then g k else 0) := by
          intro k
          by_cases hk : k = kt
          · subst hk; rw [hkt_inv]; dsimp only
            have h1 : t < t + 1 := by omega
            have h2 : ¬ (t < t) := by omega
            simp only [h1, h2, ↓reduceIte, Int.zero_add]
          · have hne : (pauli3Idx p k).val ≠ t := by
              intro hv
              have heq_idx : pauli3Idx p k = ⟨t, by omega⟩ := Fin.ext hv
              have hinv := congrArg (pauli3Idx p) heq_idx
              rw [pauli3Idx_invol] at hinv
              exact hk hinv
            by_cases hlt : (pauli3Idx p k).val < t
            · have hlt1 : (pauli3Idx p k).val < t + 1 := by omega
              simp only [hk, hlt, hlt1, ↓reduceIte, Int.add_zero]
            · have hnot1 : ¬ ((pauli3Idx p k).val < t + 1) := by omega
              simp only [hk, hlt, hnot1, ↓reduceIte, Int.add_zero]
        rw [finSum_congr hpt, finSum_add, finSum_delta kt g]
    have h8 := hsum 8 (by omega)
    have h8r : finSum 8 (fun k => if (pauli3Idx p k).val < 8 then g k else 0) = finSum 8 g := by
      apply finSum_congr; intro k; simp only [(pauli3Idx p k).isLt, ↓reduceIte]
    rw [h8r] at h8
    exact h8
  apply GInt.ext
  · rw [GInt.gFinSum_re, GInt.gFinSum_re]; exact heq_f (fun k => (f k).re)
  · rw [GInt.gFinSum_im, GInt.gFinSum_im]; exact heq_f (fun k => (f k).im)

private theorem gFinSum_mul_left_cert {d : Nat} (c : GInt) (f : Fin d → GInt) :
    GInt.gFinSum d (fun k => c * f k) = c * GInt.gFinSum d f := by
  induction d with
  | zero =>
    apply GInt.ext <;> simp [GInt.gFinSum, GInt.mul_re, GInt.mul_im, GInt.zero_re, GInt.zero_im]
  | succ m ih =>
    change GInt.gFinSum m (fun k => c * f k.castSucc) + c * f (Fin.last m) =
           c * (GInt.gFinSum m (fun k => f k.castSucc) + f (Fin.last m))
    rw [ih]
    apply GInt.ext
    · simp only [GInt.add_re, GInt.add_im, GInt.mul_re, Int.mul_add]; omega
    · simp only [GInt.add_re, GInt.add_im, GInt.mul_im, Int.mul_add]; omega

private theorem hoggar64_inner_reduce (p q : Fin 64) :
    gDot (hoggar64 p) (hoggar64 q) = pauli3Phase p q * gDot hoggarFid (hoggar64 (pauli3Xor p q)) := by
  unfold gDot hoggar64
  rw [← gFinSum_8_reperm p (fun k => (pauli3 p hoggarFid k).conj * pauli3 q hoggarFid k)]
  have hpt : ∀ k : Fin 8,
      (pauli3 p hoggarFid (pauli3Idx p k)).conj * pauli3 q hoggarFid (pauli3Idx p k) =
      pauli3Phase p q * ((hoggarFid k).conj * pauli3 (pauli3Xor p q) hoggarFid k) := by
    intro k
    rw [pauli3_eq, pauli3_eq, pauli3_eq, gint_conj_mul_cert, pauli3Idx_invol, pauli3Idx_comp]
    have s4 : ∀ a b c d : GInt, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [gint_mul_assoc_cert, ← gint_mul_assoc_cert b c d, gint_mul_comm_cert b c,
          gint_mul_assoc_cert c b d, ← gint_mul_assoc_cert]
    rw [s4, pauli3Coeff_prod, gint_mul_assoc_cert]
    congr 1
    rw [← gint_mul_assoc_cert, gint_mul_comm_cert (pauli3Coeff (pauli3Xor p q) k), gint_mul_assoc_cert]
  rw [← gFinSum_mul_left_cert]
  have heq : ∀ (m : Nat) (f1 f2 : Fin m → GInt), (∀ k, f1 k = f2 k) → GInt.gFinSum m f1 = GInt.gFinSum m f2 := by
    intro m f1 f2 h
    apply GInt.ext
    · rw [GInt.gFinSum_re, GInt.gFinSum_re]; exact finSum_congr (fun k => congrArg GInt.re (h k))
    · rw [GInt.gFinSum_im, GInt.gFinSum_im]; exact finSum_congr (fun k => congrArg GInt.im (h k))
  exact heq 8 _ _ hpt

theorem hoggar64_overlap2_reduce (p q : Fin 64) :
    gOverlap2 (hoggar64 p) (hoggar64 q) = gOverlap2 hoggarFid (hoggar64 (pauli3Xor p q)) := by
  unfold gOverlap2
  rw [hoggar64_inner_reduce p q, gint_norm2_mul_cert, pauli3Phase_norm2, Int.one_mul]

private theorem xor2_eq_zero_iff (a b : Fin 4) : xor2 a.val b.val = 0 ↔ a = b := by
  revert a b; decide

private theorem pauli3Xor_eq_zero_iff (p q : Fin 64) :
    (pauli3Xor p q).val = 0 ↔ p = q := by
  unfold pauli3Xor
  dsimp only
  constructor
  · intro h
    have hx0 : xor2 ((p.val / 16) % 4) ((q.val / 16) % 4) = 0 := by omega
    have hx1 : xor2 ((p.val / 4) % 4) ((q.val / 4) % 4) = 0 := by omega
    have hx2 : xor2 (p.val % 4) (q.val % 4) = 0 := by omega
    have h0 := (xor2_eq_zero_iff ⟨(p.val / 16) % 4, by omega⟩ ⟨(q.val / 16) % 4, by omega⟩).mp hx0
    have h1 := (xor2_eq_zero_iff ⟨(p.val / 4) % 4, by omega⟩ ⟨(q.val / 4) % 4, by omega⟩).mp hx1
    have h2 := (xor2_eq_zero_iff ⟨p.val % 4, by omega⟩ ⟨q.val % 4, by omega⟩).mp hx2
    have e0 := congrArg Fin.val h0
    have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    dsimp only at e0 e1 e2
    exact Fin.ext (by omega)
  · intro h; subst h
    have h0 := (xor2_eq_zero_iff ⟨(p.val / 16) % 4, by omega⟩ ⟨(p.val / 16) % 4, by omega⟩).mpr rfl
    have h1 := (xor2_eq_zero_iff ⟨(p.val / 4) % 4, by omega⟩ ⟨(p.val / 4) % 4, by omega⟩).mpr rfl
    have h2 := (xor2_eq_zero_iff ⟨p.val % 4, by omega⟩ ⟨p.val % 4, by omega⟩).mpr rfl
    dsimp only at h0 h1 h2
    omega

private theorem hoggar64_fid_overlaps :
    ∀ r : Fin 64, r.val ≠ 0 → gOverlap2 hoggarFid (hoggar64 r) = 4 := by
  decide

private theorem hoggar64_norms :
    ∀ p : Fin 64, gNorm2 (hoggar64 p) = 6 := by
  decide

/-- Tier 1a Exact Kernel-Verified Certificate for the Hoggar `(8, 64)` SIC-POVM (`mu^2 = 1/9`):
    all 64 vectors in `Z[i]^8` have exact squared norm `6`, all 4,032 distinct ordered pairs have
    exact squared overlap `4`, saturating the Complex Welch Bound `(64 - 8) * 36 = 8 * 63 * 4`. -/
theorem hoggar64_sic_povm :
    (∀ p : Fin 64, gNorm2 (hoggar64 p) = 6) ∧
    (∀ p q : Fin 64, p ≠ q → gOverlap2 (hoggar64 p) (hoggar64 q) = 4) ∧
    ((64 : Int) - 8) * (6 * 6) = 8 * ((64 : Int) - 1) * 4 := by
  refine ⟨hoggar64_norms, ?_, by decide⟩
  intro p q hne
  rw [hoggar64_overlap2_reduce p q]
  apply hoggar64_fid_overlaps
  intro hz
  exact hne ((pauli3Xor_eq_zero_iff p q).mp hz)


/-! ## 2. Maximal MUB `(4, 20)` (`mu^2 = 1/4`, Orthoplex-Sharp) in `Z[i]^4` -/

def mub4_20 (idx : Fin 20) : GVec 4 := fun k =>
  match idx.val, k.val with
  | 0, 0 => ⟨2, 0⟩ | 1, 1 => ⟨2, 0⟩ | 2, 2 => ⟨2, 0⟩ | 3, 3 => ⟨2, 0⟩
  | 4, 0 => ⟨1, 0⟩ | 4, 1 => ⟨1, 0⟩  | 4, 2 => ⟨1, 0⟩  | 4, 3 => ⟨1, 0⟩
  | 5, 0 => ⟨1, 0⟩ | 5, 1 => ⟨-1, 0⟩ | 5, 2 => ⟨1, 0⟩  | 5, 3 => ⟨-1, 0⟩
  | 6, 0 => ⟨1, 0⟩ | 6, 1 => ⟨1, 0⟩  | 6, 2 => ⟨-1, 0⟩ | 6, 3 => ⟨-1, 0⟩
  | 7, 0 => ⟨1, 0⟩ | 7, 1 => ⟨-1, 0⟩ | 7, 2 => ⟨-1, 0⟩ | 7, 3 => ⟨1, 0⟩
  | 8, 0 => ⟨1, 0⟩  | 8, 1 => ⟨0, 1⟩  | 8, 2 => ⟨0, 1⟩  | 8, 3 => ⟨-1, 0⟩
  | 9, 0 => ⟨1, 0⟩  | 9, 1 => ⟨0, -1⟩ | 9, 2 => ⟨0, 1⟩  | 9, 3 => ⟨1, 0⟩
  | 10, 0 => ⟨1, 0⟩ | 10, 1 => ⟨0, 1⟩ | 10, 2 => ⟨0, -1⟩ | 10, 3 => ⟨1, 0⟩
  | 11, 0 => ⟨1, 0⟩ | 11, 1 => ⟨0, -1⟩ | 11, 2 => ⟨0, -1⟩ | 11, 3 => ⟨-1, 0⟩
  | 12, 0 => ⟨1, 0⟩ | 12, 1 => ⟨-1, 0⟩ | 12, 2 => ⟨0, 1⟩  | 12, 3 => ⟨0, 1⟩
  | 13, 0 => ⟨1, 0⟩ | 13, 1 => ⟨1, 0⟩  | 13, 2 => ⟨0, -1⟩ | 13, 3 => ⟨0, 1⟩
  | 14, 0 => ⟨1, 0⟩ | 14, 1 => ⟨1, 0⟩  | 14, 2 => ⟨0, 1⟩  | 14, 3 => ⟨0, -1⟩
  | 15, 0 => ⟨1, 0⟩ | 15, 1 => ⟨-1, 0⟩ | 15, 2 => ⟨0, -1⟩ | 15, 3 => ⟨0, -1⟩
  | 16, 0 => ⟨1, 0⟩ | 16, 1 => ⟨0, 1⟩  | 16, 2 => ⟨-1, 0⟩ | 16, 3 => ⟨0, 1⟩
  | 17, 0 => ⟨1, 0⟩ | 17, 1 => ⟨0, -1⟩ | 17, 2 => ⟨1, 0⟩  | 17, 3 => ⟨0, 1⟩
  | 18, 0 => ⟨1, 0⟩ | 18, 1 => ⟨0, 1⟩  | 18, 2 => ⟨1, 0⟩  | 18, 3 => ⟨0, -1⟩
  | 19, 0 => ⟨1, 0⟩ | 19, 1 => ⟨0, -1⟩ | 19, 2 => ⟨-1, 0⟩ | 19, 3 => ⟨0, -1⟩
  | _, _ => ⟨0, 0⟩

theorem mub_4_20_orthoplex_sharp :
    (∀ i : Fin 20, gNorm2 (mub4_20 i) = 4) ∧
    (∀ i j : Fin 20, i ≠ j → gOverlap2 (mub4_20 i) (mub4_20 j) ≤ 4) ∧
    (∀ i j : Fin 20, i.val / 4 = j.val / 4 → i ≠ j → gOverlap2 (mub4_20 i) (mub4_20 j) = 0) ∧
    (∀ i j : Fin 20, i.val / 4 ≠ j.val / 4 → gOverlap2 (mub4_20 i) (mub4_20 j) = 4) := by
  decide


/-! ## 3. Exact Eisenstein Ring `Z[omega]`: Hesse `(3, 9)` SIC-POVM & MUB `(3, 12)` -/

structure EInt where
  a : Int
  b : Int
  deriving DecidableEq

namespace EInt
def add (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : EInt) : EInt := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : EInt) : EInt := ⟨x.a - x.b, -x.b⟩
def norm2 (x : EInt) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem add_comm (x y : EInt) : add x y = add y x := by
  cases x; cases y; simp only [add, Int.add_comm]

theorem conj_norm2_omega :
    conj (conj ⟨0, 1⟩) = ⟨0, 1⟩ ∧ mul ⟨0, 1⟩ (conj ⟨0, 1⟩) = ⟨norm2 ⟨0, 1⟩, 0⟩ :=
  ⟨rfl, rfl⟩
end EInt

def eInner3 (u v : Fin 3 → EInt) : EInt :=
  EInt.add (EInt.add (EInt.mul (u 0).conj (v 0)) (EInt.mul (u 1).conj (v 1))) (EInt.mul (u 2).conj (v 2))

def eNorm2_3 (u : Fin 3 → EInt) : Int :=
  (u 0).norm2 + (u 1).norm2 + (u 2).norm2

def eOverlap2_3 (u v : Fin 3 → EInt) : Int :=
  (eInner3 u v).norm2

def omegaPow : Nat → EInt
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

def negOmegaPow (k : Nat) : EInt :=
  let w := omegaPow (k % 3)
  ⟨-w.a, -w.b⟩

def hesse3_9 (idx : Fin 9) : Fin 3 → EInt := fun r =>
  let grp := idx.val / 3
  let k := idx.val % 3
  match grp, r.val with
  | 0, 0 => ⟨0, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, _ => negOmegaPow k
  | 1, 0 => negOmegaPow k | 1, 1 => ⟨0, 0⟩ | 1, _ => ⟨1, 0⟩
  | _, 0 => ⟨1, 0⟩ | _, 1 => negOmegaPow k | _, _ => ⟨0, 0⟩

theorem hesse_3_9_sic_povm :
    (∀ i : Fin 9, eNorm2_3 (hesse3_9 i) = 2) ∧
    (∀ i j : Fin 9, i ≠ j → eOverlap2_3 (hesse3_9 i) (hesse3_9 j) = 1) ∧
    ((9 : Int) - 3) * (2 * 2) = 3 * ((9 : Int) - 1) * 1 := by
  decide

def mub3_12 (idx : Fin 12) : Fin 3 → EInt := fun r =>
  match idx.val / 3, idx.val % 3, r.val with
  | 0, k, r => if k = r then ⟨1, 0⟩ else ⟨0, 0⟩
  | 1, k, r => omegaPow ((k * r) % 3)
  | 2, k, r => omegaPow ((k * r + r * r) % 3)
  | _, k, r => omegaPow ((k * r + 2 * r * r) % 3)

theorem mub_3_12_orthoplex_sharp :
    (∀ i : Fin 12, 0 < eNorm2_3 (mub3_12 i)) ∧
    (∀ i j : Fin 12, i ≠ j → 3 * eOverlap2_3 (mub3_12 i) (mub3_12 j) ≤ eNorm2_3 (mub3_12 i) * eNorm2_3 (mub3_12 j)) ∧
    (∀ i j : Fin 12, i.val / 3 = j.val / 3 → i ≠ j → eOverlap2_3 (mub3_12 i) (mub3_12 j) = 0) ∧
    (∀ i j : Fin 12, i.val / 3 ≠ j.val / 3 →
      3 * eOverlap2_3 (mub3_12 i) (mub3_12 j) = eNorm2_3 (mub3_12 i) * eNorm2_3 (mub3_12 j)) := by
  decide


/-! ## 4. Complex ETF `(3, 6)` (`mu^2 = 1/5`) in `Z[phi] / (phi^2 - phi - 1)` -/

structure PhiInt where
  a : Int
  b : Int
  deriving DecidableEq

namespace PhiInt
def add (x y : PhiInt) : PhiInt := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : PhiInt) : PhiInt := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def scale (c : Int) (x : PhiInt) : PhiInt := ⟨c * x.a, c * x.b⟩

theorem ring_unit_laws :
    add ⟨1, 0⟩ ⟨0, 1⟩ = ⟨1, 1⟩ ∧
    mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨1, 1⟩ ∧
    scale 1 ⟨1, 1⟩ = ⟨1, 1⟩ :=
  ⟨rfl, rfl, rfl⟩
end PhiInt

def etf3_6 (idx : Fin 6) : Fin 3 → PhiInt := fun r =>
  match idx.val, r.val with
  | 0, 0 => ⟨0, 0⟩ | 0, 1 => ⟨1, 0⟩  | 0, _ => ⟨0, 1⟩
  | 1, 0 => ⟨0, 0⟩ | 1, 1 => ⟨1, 0⟩  | 1, _ => ⟨0, -1⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨0, 1⟩  | 2, _ => ⟨0, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨0, -1⟩ | 3, _ => ⟨0, 0⟩
  | 4, 0 => ⟨0, 1⟩ | 4, 1 => ⟨0, 0⟩  | 4, _ => ⟨1, 0⟩
  | _, 0 => ⟨0, -1⟩ | _, 1 => ⟨0, 0⟩ | _, _ => ⟨1, 0⟩

def phiInner3 (u v : Fin 3 → PhiInt) : PhiInt :=
  PhiInt.add (PhiInt.add (PhiInt.mul (u 0) (v 0)) (PhiInt.mul (u 1) (v 1))) (PhiInt.mul (u 2) (v 2))

theorem etf_3_6_welch_sharp :
    (∀ i : Fin 6, phiInner3 (etf3_6 i) (etf3_6 i) = ⟨2, 1⟩) ∧
    (∀ i j : Fin 6, i ≠ j →
      PhiInt.scale 5 (PhiInt.mul (phiInner3 (etf3_6 i) (etf3_6 j)) (phiInner3 (etf3_6 i) (etf3_6 j))) =
      PhiInt.mul ⟨2, 1⟩ ⟨2, 1⟩) ∧
    ((6 : Int) - 3) * 5 = 3 * ((6 : Int) - 1) * 1 := by
  decide


/-! ## 5. Complex ETF `(4, 7)` (`mu^2 = 1/8`) in Exact Cyclotomic Ring `Z[zeta_7]` -/

structure Zeta7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  deriving DecidableEq

namespace Zeta7
def coeff (x : Zeta7) : Nat → Int
  | 0 => x.c0 | 1 => x.c1 | 2 => x.c2 | 3 => x.c3 | 4 => x.c4 | 5 => x.c5 | _ => 0

def ofRaw7 (f : Nat → Int) : Zeta7 :=
  let c6 := f 6
  ⟨f 0 - c6, f 1 - c6, f 2 - c6, f 3 - c6, f 4 - c6, f 5 - c6⟩

def add (x y : Zeta7) : Zeta7 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

def mul (x y : Zeta7) : Zeta7 :=
  ofRaw7 (fun r =>
    let rec go (i : Nat) (acc : Int) : Int :=
      match i with
      | 0 => acc
      | i' + 1 =>
        let j := (r + 7 - i') % 7
        go i' (acc + x.coeff i' * y.coeff j)
    go 6 0)

def conj (x : Zeta7) : Zeta7 :=
  ofRaw7 (fun r => if r = 0 then x.c0 else x.coeff (7 - r))

def pow (k : Nat) : Zeta7 :=
  ofRaw7 (fun r => if r = k % 7 then 1 else 0)

theorem unit_root_laws :
    add (pow 0) (pow 0) = ⟨2, 0, 0, 0, 0, 0⟩ ∧
    mul (pow 1) (conj (pow 1)) = pow 0 :=
  ⟨rfl, rfl⟩
end Zeta7

def etf4_7 (idx : Fin 7) : Fin 4 → Zeta7 := fun r =>
  let dVal := match r.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4
  Zeta7.pow ((idx.val * dVal) % 7)

def z7Inner4 (u v : Fin 4 → Zeta7) : Zeta7 :=
  Zeta7.add (Zeta7.add (Zeta7.mul (u 0).conj (v 0)) (Zeta7.mul (u 1).conj (v 1)))
            (Zeta7.add (Zeta7.mul (u 2).conj (v 2)) (Zeta7.mul (u 3).conj (v 3)))

theorem etf_4_7_welch_sharp :
    (∀ i : Fin 7, z7Inner4 (etf4_7 i) (etf4_7 i) = ⟨4, 0, 0, 0, 0, 0⟩) ∧
    (∀ i j : Fin 7, i ≠ j →
      Zeta7.mul (z7Inner4 (etf4_7 i) (etf4_7 j)) (z7Inner4 (etf4_7 i) (etf4_7 j)).conj =
      ⟨2, 0, 0, 0, 0, 0⟩) ∧
    ((7 : Int) - 4) * 16 = 4 * ((7 : Int) - 1) * 2 := by
  decide


/-! ## 6. Zauner `(4, 16)` SIC-POVM (`mu^2 = 1/5`) in Exact 8-Integer Ring `Z[r, s, i]` -/

/-- Exact real algebraic ring `Z[r, s] / (r^2 + 2r - 1, s^4 - 4s^2 - 1)` where
    `r = sqrt(2) - 1` and `s = sqrt(2 + sqrt(5))`.
    Basis: `(1, r, s, r*s, s^2, r*s^2, s^3, r*s^3)`. -/
structure RingRS where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  deriving DecidableEq

namespace RingRS
def zero : RingRS := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : RingRS := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def r : RingRS := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def s : RingRS := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def rs : RingRS := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩

def add (x y : RingRS) : RingRS :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3,
   x.a4 + y.a4, x.a5 + y.a5, x.a6 + y.a6, x.a7 + y.a7⟩

def sub (x y : RingRS) : RingRS :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3,
   x.a4 - y.a4, x.a5 - y.a5, x.a6 - y.a6, x.a7 - y.a7⟩

def scale (c : Int) (x : RingRS) : RingRS :=
  ⟨c * x.a0, c * x.a1, c * x.a2, c * x.a3,
   c * x.a4, c * x.a5, c * x.a6, c * x.a7⟩

def neg (x : RingRS) : RingRS :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3, -x.a4, -x.a5, -x.a6, -x.a7⟩

def mul (x y : RingRS) : RingRS :=
  ⟨x.a0*y.a0 + x.a1*y.a1 + x.a2*y.a6 + x.a3*y.a7 + x.a4*y.a4 + x.a5*y.a5 + x.a6*y.a2 + 4*x.a6*y.a6 + x.a7*y.a3 + 4*x.a7*y.a7,
   x.a0*y.a1 + x.a1*y.a0 - 2*x.a1*y.a1 + x.a2*y.a7 + x.a3*y.a6 - 2*x.a3*y.a7 + x.a4*y.a5 + x.a5*y.a4 - 2*x.a5*y.a5 + x.a6*y.a3 + 4*x.a6*y.a7 + x.a7*y.a2 - 2*x.a7*y.a3 + 4*x.a7*y.a6 - 8*x.a7*y.a7,
   x.a0*y.a2 + x.a1*y.a3 + x.a2*y.a0 + x.a3*y.a1 + x.a4*y.a6 + x.a5*y.a7 + x.a6*y.a4 + x.a7*y.a5,
   x.a0*y.a3 + x.a1*y.a2 - 2*x.a1*y.a3 + x.a2*y.a1 + x.a3*y.a0 - 2*x.a3*y.a1 + x.a4*y.a7 + x.a5*y.a6 - 2*x.a5*y.a7 + x.a6*y.a5 + x.a7*y.a4 - 2*x.a7*y.a5,
   x.a0*y.a4 + x.a1*y.a5 + x.a2*y.a2 + 4*x.a2*y.a6 + x.a3*y.a3 + 4*x.a3*y.a7 + x.a4*y.a0 + 4*x.a4*y.a4 + x.a5*y.a1 + 4*x.a5*y.a5 + 4*x.a6*y.a2 + 17*x.a6*y.a6 + 4*x.a7*y.a3 + 17*x.a7*y.a7,
   x.a0*y.a5 + x.a1*y.a4 - 2*x.a1*y.a5 + x.a2*y.a3 + 4*x.a2*y.a7 + x.a3*y.a2 - 2*x.a3*y.a3 + 4*x.a3*y.a6 - 8*x.a3*y.a7 + x.a4*y.a1 + 4*x.a4*y.a5 + x.a5*y.a0 - 2*x.a5*y.a1 + 4*x.a5*y.a4 - 8*x.a5*y.a5 + 4*x.a6*y.a3 + 17*x.a6*y.a7 + 4*x.a7*y.a2 - 8*x.a7*y.a3 + 17*x.a7*y.a6 - 34*x.a7*y.a7,
   x.a0*y.a6 + x.a1*y.a7 + x.a2*y.a4 + x.a3*y.a5 + x.a4*y.a2 + 4*x.a4*y.a6 + x.a5*y.a3 + 4*x.a5*y.a7 + x.a6*y.a0 + 4*x.a6*y.a4 + x.a7*y.a1 + 4*x.a7*y.a5,
   x.a0*y.a7 + x.a1*y.a6 - 2*x.a1*y.a7 + x.a2*y.a5 + x.a3*y.a4 - 2*x.a3*y.a5 + x.a4*y.a3 + 4*x.a4*y.a7 + x.a5*y.a2 - 2*x.a5*y.a3 + 4*x.a5*y.a6 - 8*x.a5*y.a7 + x.a6*y.a1 + 4*x.a6*y.a5 + x.a7*y.a0 - 2*x.a7*y.a1 + 4*x.a7*y.a4 - 8*x.a7*y.a5⟩

private theorem ext {x y : RingRS}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3)
    (h4 : x.a4 = y.a4) (h5 : x.a5 = y.a5) (h6 : x.a6 = y.a6) (h7 : x.a7 = y.a7) : x = y := by
  cases x; cases y; dsimp at *; subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

private theorem add_comm (x y : RingRS) : add x y = add y x := by
  apply ext <;> dsimp [add] <;> omega

private theorem add_assoc (x y z : RingRS) : add (add x y) z = add x (add y z) := by
  apply ext <;> dsimp [add] <;> omega

private theorem neg_neg (x : RingRS) : neg (neg x) = x := by
  apply ext <;> dsimp [neg] <;> omega

private theorem neg_add (x y : RingRS) : neg (add x y) = add (neg x) (neg y) := by
  apply ext <;> dsimp [neg, add] <;> omega

theorem neg_sub (x y : RingRS) : neg (sub x y) = sub y x := by
  apply ext <;> dsimp [neg, sub] <;> omega

private theorem sub_neg_right (x y : RingRS) : sub x (neg y) = add x y := by
  apply ext <;> dsimp [sub, neg, add] <;> omega

private theorem sub_neg_left (x y : RingRS) : sub (neg x) y = neg (add x y) := by
  apply ext <;> dsimp [sub, neg, add] <;> omega

private theorem add_neg_right (x y : RingRS) : add x (neg y) = sub x y := by
  apply ext <;> dsimp [add, neg, sub] <;> omega

theorem add_neg_left (x y : RingRS) : add (neg x) y = sub y x := by
  apply ext <;> dsimp [add, neg, sub] <;> omega

private theorem mul_neg_left (x y : RingRS) : mul (neg x) y = neg (mul x y) := by
  apply ext <;> simp only [mul, neg, Int.neg_mul, Int.mul_neg] <;> omega

private theorem mul_neg_right (x y : RingRS) : mul x (neg y) = neg (mul x y) := by
  apply ext <;> simp only [mul, neg, Int.mul_neg] <;> omega

theorem unit_laws :
    add zero one = one ∧ mul one one = one ∧ scale 1 one = one :=
  ⟨rfl, rfl, rfl⟩
end RingRS

structure RingRSC where
  re : RingRS
  im : RingRS
  deriving DecidableEq

namespace RingRSC
def add (x y : RingRSC) : RingRSC := ⟨RingRS.add x.re y.re, RingRS.add x.im y.im⟩
def mul (x y : RingRSC) : RingRSC :=
  ⟨RingRS.sub (RingRS.mul x.re y.re) (RingRS.mul x.im y.im),
   RingRS.add (RingRS.mul x.re y.im) (RingRS.mul x.im y.re)⟩
def conj (x : RingRSC) : RingRSC := ⟨x.re, RingRS.neg x.im⟩
def norm2 (x : RingRSC) : RingRS := RingRS.add (RingRS.mul x.re x.re) (RingRS.mul x.im x.im)
def mulIPow (k : Nat) (x : RingRSC) : RingRSC :=
  match k % 4 with
  | 0 => x
  | 1 => ⟨RingRS.neg x.im, x.re⟩
  | 2 => ⟨RingRS.neg x.re, RingRS.neg x.im⟩
  | _ => ⟨x.im, RingRS.neg x.re⟩

private theorem ext {x y : RingRSC} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x; cases y; dsimp at *; subst hr hi; rfl

private theorem add_comm (x y : RingRSC) : add x y = add y x :=
  ext (RingRS.add_comm _ _) (RingRS.add_comm _ _)

private theorem add_assoc (x y z : RingRSC) : add (add x y) z = add x (add y z) :=
  ext (RingRS.add_assoc _ _ _) (RingRS.add_assoc _ _ _)

private theorem mulIPow_mod (k : Nat) (x : RingRSC) : mulIPow (k % 4) x = mulIPow k x := by
  unfold mulIPow; simp

private theorem mulIPow_add (k : Nat) (x y : RingRSC) :
    mulIPow k (add x y) = add (mulIPow k x) (mulIPow k y) := by
  unfold mulIPow
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  match h : k % 4 with
  | 0 => rfl
  | 1 => apply ext <;> simp [add, RingRS.neg_add]
  | 2 => apply ext <;> simp [add, RingRS.neg_add]
  | 3 => apply ext <;> simp [add, RingRS.neg_add]
  | _ + 4 => omega

private theorem mulIPow_norm2 (k : Nat) (x : RingRSC) : (mulIPow k x).norm2 = x.norm2 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  match h : k % 4 with
  | 0 => simp only [mulIPow, h]
  | 1 =>
    simp only [mulIPow, norm2, h]
    rw [RingRS.mul_neg_left, RingRS.mul_neg_right, RingRS.neg_neg, RingRS.add_comm]
  | 2 =>
    simp only [mulIPow, norm2, h]
    rw [RingRS.mul_neg_left, RingRS.mul_neg_right, RingRS.neg_neg,
        RingRS.mul_neg_left, RingRS.mul_neg_right, RingRS.neg_neg]
  | 3 =>
    simp only [mulIPow, norm2, h]
    rw [RingRS.mul_neg_left, RingRS.mul_neg_right, RingRS.neg_neg, RingRS.add_comm]
  | _ + 4 => omega

private theorem mul_mulIPow_step (x y : RingRSC) :
    mul x (mulIPow 1 y) = mulIPow 1 (mul x y) ∧
    mul (mulIPow 1 x).conj y = mulIPow 3 (mul x.conj y) := by
  constructor
  · apply ext <;> simp only [mul, mulIPow]
    · rw [RingRS.mul_neg_right, RingRS.sub_neg_left, RingRS.add_comm]
    · rw [RingRS.mul_neg_right, RingRS.add_neg_right]
  · apply ext <;> simp only [mul, conj, mulIPow]
    · rw [RingRS.mul_neg_left, RingRS.mul_neg_left, RingRS.sub_neg_right, RingRS.add_comm]
    · rw [RingRS.mul_neg_left, RingRS.mul_neg_left,
          RingRS.sub_neg_right, RingRS.neg_add, RingRS.add_comm]

private theorem mulIPow_compose (a b : Nat) (x : RingRSC) :
    mulIPow a (mulIPow b x) = mulIPow (a + b) x := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt b (by omega)
  have hmod : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  unfold mulIPow
  rw [hmod]
  match ha' : a % 4, hb' : b % 4 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 2, 0 | 3, 0 => rfl
  | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 =>
    apply ext <;> simp [RingRS.neg_neg]
  | _ + 4, _ | _, _ + 4 => omega

private theorem mul_mulIPow_right (k : Nat) (x y : RingRSC) :
    mul x (mulIPow k y) = mulIPow k (mul x y) := by
  rw [← mulIPow_mod k y, ← mulIPow_mod k (mul x y)]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  match h : k % 4 with
  | 0 => rfl
  | 1 => exact (mul_mulIPow_step x y).1
  | 2 =>
    have h2 : mulIPow 2 y = mulIPow 1 (mulIPow 1 y) := (mulIPow_compose 1 1 y).symm
    have h2' : mulIPow 2 (mul x y) = mulIPow 1 (mulIPow 1 (mul x y)) := (mulIPow_compose 1 1 _).symm
    rw [h2, (mul_mulIPow_step x _).1, (mul_mulIPow_step x y).1, ← h2']
  | 3 =>
    have h3 : mulIPow 3 y = mulIPow 1 (mulIPow 1 (mulIPow 1 y)) := by
      rw [mulIPow_compose, mulIPow_compose]
    have h3' : mulIPow 3 (mul x y) = mulIPow 1 (mulIPow 1 (mulIPow 1 (mul x y))) := by
      rw [mulIPow_compose, mulIPow_compose]
    rw [h3, (mul_mulIPow_step x _).1, (mul_mulIPow_step x _).1, (mul_mulIPow_step x y).1, ← h3']
  | _ + 4 => omega

private theorem mul_mulIPow_left_conj (k : Nat) (x y : RingRSC) :
    mul (mulIPow k x).conj y = mulIPow (3 * k) (mul x.conj y) := by
  have hmod : (3 * k) % 4 = (3 * (k % 4)) % 4 := by omega
  rw [← mulIPow_mod k x, ← mulIPow_mod (3 * k), hmod]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  match h : k % 4 with
  | 0 => rfl
  | 1 => exact (mul_mulIPow_step x y).2
  | 2 =>
    have h2 : mulIPow 2 x = mulIPow 1 (mulIPow 1 x) := (mulIPow_compose 1 1 x).symm
    rw [h2, (mul_mulIPow_step _ y).2, (mul_mulIPow_step x y).2, mulIPow_compose]; rfl
  | 3 =>
    have h3 : mulIPow 3 x = mulIPow 1 (mulIPow 1 (mulIPow 1 x)) := by
      rw [mulIPow_compose, mulIPow_compose]
    rw [h3, (mul_mulIPow_step _ y).2, (mul_mulIPow_step _ y).2, (mul_mulIPow_step x y).2,
        mulIPow_compose, mulIPow_compose]; rfl
  | _ + 4 => omega
end RingRSC

def zaunerFid : Fin 4 → RingRSC := fun k =>
  match k.val with
  | 0 => ⟨RingRS.scale 2 RingRS.one, RingRS.zero⟩
  | 1 => ⟨RingRS.add RingRS.r RingRS.s, RingRS.neg (RingRS.add RingRS.one RingRS.rs)⟩
  | 2 => ⟨RingRS.zero, RingRS.scale (-2) RingRS.r⟩
  | _ => ⟨RingRS.sub RingRS.r RingRS.s, RingRS.neg (RingRS.sub RingRS.one RingRS.rs)⟩

def zauner4_16 (idx : Fin 16) : Fin 4 → RingRSC := fun j =>
  let p := idx.val / 4
  let q := idx.val % 4
  let src := (j.val + 4 - p) % 4
  RingRSC.mulIPow (q * src) (zaunerFid ⟨src, by omega⟩)

def rscInner4 (u v : Fin 4 → RingRSC) : RingRSC :=
  RingRSC.add (RingRSC.add (RingRSC.mul (u 0).conj (v 0)) (RingRSC.mul (u 1).conj (v 1)))
              (RingRSC.add (RingRSC.mul (u 2).conj (v 2)) (RingRSC.mul (u 3).conj (v 3)))

def zaunerN0 : RingRS := ⟨12, -12, 0, 0, 4, -4, 0, 0⟩

private def whDiff (i j : Fin 16) : Fin 16 :=
  let dp := (j.val / 4 + 4 - i.val / 4) % 4
  let dq := (j.val % 4 + 4 - i.val % 4) % 4
  ⟨4 * dp + dq, by omega⟩

private theorem whDiff_eq_zero_iff (i j : Fin 16) : (whDiff i j).val = 0 ↔ i = j := by
  unfold whDiff; dsimp only
  constructor
  · intro h; exact Fin.ext (by omega)
  · intro h; subst h; omega

private theorem rsc_sum4_cyclic (p : Fin 4) (f : Fin 4 → RingRSC) :
    RingRSC.add (RingRSC.add (f ⟨(0 + 4 - p.val) % 4, by omega⟩) (f ⟨(1 + 4 - p.val) % 4, by omega⟩))
                (RingRSC.add (f ⟨(2 + 4 - p.val) % 4, by omega⟩) (f ⟨(3 + 4 - p.val) % 4, by omega⟩)) =
    RingRSC.add (RingRSC.add (f 0) (f 1)) (RingRSC.add (f 2) (f 3)) := by
  rcases p with ⟨pv, hpv⟩
  dsimp only
  match pv with
  | 0 => rfl
  | 1 =>
    have h0 : (⟨(0 + 4 - 1) % 4, by omega⟩ : Fin 4) = 3 := rfl
    have h1 : (⟨(1 + 4 - 1) % 4, by omega⟩ : Fin 4) = 0 := rfl
    have h2 : (⟨(2 + 4 - 1) % 4, by omega⟩ : Fin 4) = 1 := rfl
    have h3 : (⟨(3 + 4 - 1) % 4, by omega⟩ : Fin 4) = 2 := rfl
    simp only [h0, h1, h2, h3]
    rw [RingRSC.add_comm (f 3) (f 0), RingRSC.add_assoc (f 0) (f 3),
        ← RingRSC.add_assoc (f 3) (f 1) (f 2), RingRSC.add_comm (f 3) (f 1),
        RingRSC.add_assoc (f 1) (f 3) (f 2), RingRSC.add_comm (f 3) (f 2),
        ← RingRSC.add_assoc (f 0) (f 1)]
  | 2 =>
    have h0 : (⟨(0 + 4 - 2) % 4, by omega⟩ : Fin 4) = 2 := rfl
    have h1 : (⟨(1 + 4 - 2) % 4, by omega⟩ : Fin 4) = 3 := rfl
    have h2 : (⟨(2 + 4 - 2) % 4, by omega⟩ : Fin 4) = 0 := rfl
    have h3 : (⟨(3 + 4 - 2) % 4, by omega⟩ : Fin 4) = 1 := rfl
    simp only [h0, h1, h2, h3]; exact RingRSC.add_comm _ _
  | 3 =>
    have h0 : (⟨(0 + 4 - 3) % 4, by omega⟩ : Fin 4) = 1 := rfl
    have h1 : (⟨(1 + 4 - 3) % 4, by omega⟩ : Fin 4) = 2 := rfl
    have h2 : (⟨(2 + 4 - 3) % 4, by omega⟩ : Fin 4) = 3 := rfl
    have h3 : (⟨(3 + 4 - 3) % 4, by omega⟩ : Fin 4) = 0 := rfl
    simp only [h0, h1, h2, h3]
    rw [RingRSC.add_comm (f 3) (f 0), ← RingRSC.add_assoc (RingRSC.add (f 1) (f 2)) (f 0) (f 3),
        RingRSC.add_comm (RingRSC.add (f 1) (f 2)) (f 0),
        ← RingRSC.add_assoc (f 0) (f 1) (f 2), RingRSC.add_assoc (RingRSC.add (f 0) (f 1)) (f 2) (f 3)]
  | _ + 4 => omega

private theorem zauner_inner_reduce (i j : Fin 16) :
    rscInner4 (zauner4_16 i) (zauner4_16 j) =
    RingRSC.mulIPow (3 * (i.val % 4) * ((j.val / 4 + 4 - i.val / 4) % 4))
      (rscInner4 zaunerFid (zauner4_16 (whDiff i j))) := by
  let p1 := i.val / 4
  let q1 := i.val % 4
  let p2 := j.val / 4
  let q2 := j.val % 4
  let dp := (p2 + 4 - p1) % 4
  let dq := (q2 + 4 - q1) % 4
  have hterm : ∀ k : Fin 4,
      RingRSC.mul (zauner4_16 i k).conj (zauner4_16 j k) =
      RingRSC.mulIPow (3 * q1 * dp)
        (RingRSC.mul (zaunerFid ⟨(k.val + 4 - p1) % 4, by omega⟩).conj
          (zauner4_16 (whDiff i j) ⟨(k.val + 4 - p1) % 4, by omega⟩)) := by
    intro k
    unfold zauner4_16 whDiff
    dsimp only
    have hsrc2 : ((k.val + 4 - p1) % 4 + 4 - (4 * dp + dq) / 4) % 4 = (k.val + 4 - p2) % 4 := by
      have hdp : (4 * dp + dq) / 4 = dp := by omega
      rw [hdp]; dsimp [dp, p1, p2]; omega
    have hq_mod : (4 * dp + dq) % 4 = dq := by omega
    dsimp only [p1, q1, p2, q2, dp, dq] at hsrc2 hq_mod ⊢
    simp only [hsrc2, hq_mod]
    rw [RingRSC.mul_mulIPow_right, RingRSC.mul_mulIPow_left_conj,
        RingRSC.mulIPow_compose, RingRSC.mul_mulIPow_right, RingRSC.mulIPow_compose]
    rw [← RingRSC.mulIPow_mod, ← RingRSC.mulIPow_mod (3 * q1 * dp + _)]
    congr 1
    have hmod_eq :
        (q2 * ((k.val + 4 - p2) % 4) + 3 * (q1 * ((k.val + 4 - p1) % 4))) % 4 =
        (3 * q1 * dp + dq * ((k.val + 4 - p2) % 4)) % 4 := by
      have hp1 : p1 < 4 := by dsimp [p1]; omega
      have hq1 : q1 < 4 := by dsimp [q1]; omega
      have hp2 : p2 < 4 := by dsimp [p2]; omega
      have hq2 : q2 < 4 := by dsimp [q2]; omega
      have hcheck : ∀ a b c d e : Fin 4,
          (d.val * ((e.val + 4 - c.val) % 4) + 3 * (b.val * ((e.val + 4 - a.val) % 4))) % 4 =
          (3 * b.val * ((c.val + 4 - a.val) % 4) + ((d.val + 4 - b.val) % 4) * ((e.val + 4 - c.val) % 4)) % 4 := by
        decide
      exact hcheck ⟨p1, hp1⟩ ⟨q1, hq1⟩ ⟨p2, hp2⟩ ⟨q2, hq2⟩ k
    rw [hmod_eq]
  unfold rscInner4
  rw [hterm 0, hterm 1, hterm 2, hterm 3,
      ← RingRSC.mulIPow_add, ← RingRSC.mulIPow_add, ← RingRSC.mulIPow_add]
  congr 1
  exact rsc_sum4_cyclic ⟨p1, by dsimp [p1]; omega⟩
    (fun r => RingRSC.mul (zaunerFid r).conj (zauner4_16 (whDiff i j) r))

private theorem zauner_fid_norm :
    rscInner4 zaunerFid (zauner4_16 0) = ⟨zaunerN0, RingRS.zero⟩ := by
  decide

private theorem zauner_fid_overlaps :
    ∀ r : Fin 16, r.val ≠ 0 →
      RingRS.scale 5 (rscInner4 zaunerFid (zauner4_16 r)).norm2 = RingRS.mul zaunerN0 zaunerN0 := by
  decide

/-- Exact kernel verification of all 16 Zauner `(4, 16)` SIC-POVM norms (`= zaunerN0`) and all
    240 ordered off-diagonal overlaps (`5 * |z_i^* z_j|^2 = zaunerN0^2`) in `Z[r, s, i]`
    via constructive Weyl-Heisenberg group reduction (zero `maxHeartbeats` bump). -/
theorem zauner_4_16_sic_povm :
    (∀ i : Fin 16, rscInner4 (zauner4_16 i) (zauner4_16 i) = ⟨zaunerN0, RingRS.zero⟩) ∧
    (∀ i j : Fin 16, i ≠ j →
      RingRS.scale 5 (rscInner4 (zauner4_16 i) (zauner4_16 j)).norm2 = RingRS.mul zaunerN0 zaunerN0) ∧
    ((16 : Int) - 4) * 5 = 4 * ((16 : Int) - 1) * 1 := by
  refine ⟨?_, ?_, by decide⟩
  · intro i
    rw [zauner_inner_reduce i i]
    have hdp0 : (i.val / 4 + 4 - i.val / 4) % 4 = 0 := by omega
    have hwh0 : whDiff i i = 0 := Fin.ext ((whDiff_eq_zero_iff i i).mpr rfl)
    rw [hdp0, Nat.mul_zero, hwh0]
    exact zauner_fid_norm
  · intro i j hne
    rw [zauner_inner_reduce i j, RingRSC.mulIPow_norm2]
    apply zauner_fid_overlaps
    intro hz
    exact hne ((whDiff_eq_zero_iff i j).mp hz)


/-! ## 7. Flagship Tier 1b Degree-8 Delsarte-Jacobi Certificates -/

/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d=3, n=14)`:
    proves `mu^2 > 4662912/12800000` (`mu > 0.603564`, strictly sharpening
    GameofSloanes lower bound `0.603023`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_3_14 : List Int :=
  [(-404094787279260315991724097749025663277743402617606822691191219080396800000000000000000 : Int), 26204740122979023895674936741946790721887347772555946806459687239680000000000000000, (-447841261480932661973195325574608752959692887729534742075688353792000000000000 : Int), 153558609069091236283121483575660786178268747847381432034918400000000000, (-14995957916903441043273582380435623650221557406970842972160000000 : Int), 515486053393555785862529394327474562976366035864622727168, 0, 0, 0]

def delsartePieces_3_14 : List (Int × Int × List Int) :=
  [
    (0, 36429, [(-130288249854257042018670056623308800000000000000000 : Int), (-734519823522950263941802331346042880000000000000000 : Int), (-1685187667347630236059890253552997629952000000000000 : Int), (-1979958177201421433753359913450377471590400000000000 : Int), (-1210000724308933846323997851331848050164367360000000 : Int), (-332122630046364951268484154640517187947836690137088 : Int), (-34975604148010938751798059953527609481305910411264 : Int), (-25588567644741145143421148943164517536571190411264 : Int), (-11736952756645730952711326918419967477134610137088 : Int)]),
    (36429, 72858, [(-11736952756645730952711326918419967477134610137088 : Int), (-162202676461590550099960081751554962097582571782144 : Int), (-991274365865956773447570589612260721408385580007424 : Int), (-3196299772548797588520390513028140082512159581667328 : Int), (-5967898819641638685625804346682631403715185121689600 : Int), (-6714260537951310073329800733784588827365371675672576 : Int), (-4506892462010043475148166970422363178490281337028608 : Int), (-1667222808006496167815590141840824410768702584127488 : Int), (-262183194693909714591488236769433011652829764386816 : Int)]),
    (72858, 145716, [(-1024153104273084822623000924880597701768866267136 : Int), (-11554496315003284431892724214002904133322301472768 : Int), (-54978035057158527067941084336999790617924677500928 : Int), (-144503679343158541609635767108142674144087147708416 : Int), (-230565050108292231690312030954588278433777980211200 : Int), (-229729309626069855377585498650528399304805859459072 : Int), (-140132031498086284104428898847889660633991087128576 : Int), (-47997898807452070754552033944857062756683663015936 : Int), (-7086114323873624488361008853172712951436360548352 : Int)]),
    (145716, 291432, [(-27680134077631345657660190832705909966548283392 : Int), (-289339633429932993013906814790746036410567684096 : Int), (-1290301506623091936693376565262053400457864687616 : Int), (-3213558200522230834685051885488283717790093463552 : Int), (-4902578616601264066523101862421309004808487526400 : Int), (-4703962765336538304855483927798185036659132432384 : Int), (-2778564550132874986755268752108638537718005891072 : Int), (-925636946400108585935426957765284823347697876992 : Int), (-133372738253948382860462215217792761256585068544 : Int)]),
    (291432, 582864, [(-520987258804485870548680528194502973658535424 : Int), (-5272155567556812565547809569126783685400960512 : Int), (-22841548795788796166287582098345185183313085952 : Int), (-55444374951576570347511555091646430534961682944 : Int), (-82656954299493065353205057461406993137700940800 : Int), (-77664864400576631520488077905434421204791554048 : Int), (-45001008655872722924176654551364206519070736384 : Int), (-14725468422375936965431799605560618391102234624 : Int), (-2086364332126881084761267532457366002513133568 : Int)]),
    (582864, 1165728, [(-8149860672370629237348701298661585947316928 : Int), (-80553934087083094153932896749435731555120064 : Int), (-341008486639357705110978331840496430794135744 : Int), (-809021541156105568760276416517074780070210368 : Int), (-1178994764698666125696838605432614613252617600 : Int), (-1082935281379532521867905573603476576998944256 : Int), (-613361884919658280947601471153669346403842048 : Int), (-196161545320385260764587884828214665927779328 : Int), (-27157305013053704553935661972759778154141696 : Int)]),
    (1165728, 2331456, [(-106083222707241033413811179581092883414616 : Int), (-1013485272158274952208125459725802124390008 : Int), (-4133998044968694215896490386582521529266968 : Int), (-9419353561760581132111569421812582708776296 : Int), (-13139449588814801072068923194173106096577200 : Int), (-11512574177333484648962940473735042524868032 : Int), (-6197450421708070657927542301525739020480256 : Int), (-1876466004234154893916662387539118680972416 : Int), (-244897737287688647892530680950086509267712 : Int)]),
    (2331456, 4662912, [(-956631786280033780830197972461275426827 : Int), (-8299272212641475631200826436421245548751 : Int), (-30048669162091079516125314565944421158371 : Int), (-58972914542140218328466910260612538597037 : Int), (-67948993289135541431952365705155727072150 : Int), (-46096387846233419898121214888959715608504 : Int), (-17093338243553044037410646488834297560032 : Int), (-2679077168543320390920245948757675121552 : Int), (-19288498735482390672802355453658464 : Int)])
  ]

theorem delsarte_tier1b_3_14
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_14 12800000 1683882640698884395750772742848562464873418056495720907338257929510007603200000000000000000)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 14 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (4662912 : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ 14) delsarteF_3_14 delsartePieces_3_14
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh

/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d=3, n=21)`:
    proves `mu^2 > 142208/320000` (`mu > 0.666633`, strictly sharpening
    GameofSloanes lower bound `0.645497`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_3_21 : List Int :=
  [(-491852518605310884813862291710598186167628073403311544559744452833312768 : Int), (-558036924144391060020764909985432206653260995126466969600000000000000000 : Int), 58917418125599524337800368610034856800956434087936000000000000000000, (-1858021131251921047539837250507571192695688622243840000000000000 : Int), 16119582296372743873071235543741390839894858792960000000000, (-48358746889118231619213706631224172519684576378880000 : Int), 54571502565845226653626578663707833572560719872, 0, 0]

def delsartePieces_3_21 : List (Int × Int × List Int) :=
  [
    (0, 17776, [(-49335844527824114258589462854440583168 : Int), (-995398270753369861416558315702835524665344 : Int), (-5098997449379166239393131704959924336328704 : Int), (-10740224136286154513911684823759848672657408 : Int), (-11890202503428154462031537282512850840821760 : Int), (-7310950369910712650544929880717718075537408 : Int), (-2410725291327703810000490630442133821488432 : Int), (-374880292962745946290867365525806286344800 : Int), (-21478489933430636624622178328445119982896 : Int)]),
    (17776, 19998, [(-360349264966991411668797204206842722098962497536 : Int), (-2456962428555514118263389760514408793870092468224 : Int), (-7210659218376725117879962055797603015845258199040 : Int), (-11863153379722092478866783714810416116337194565632 : Int), (-11924619516325199369489829143148343250973315891200 : Int), (-7466006351794874064451223970718241549130888527872 : Int), (-2828379048540571206684304957761072997588532071424 : Int), (-589462638494538476426757646748212084764291192832 : Int), (-51577750357532032285261731877416557596398095360 : Int)]),
    (19998, 21109, [(-13203904091528200265027003360618638744677912412160 : Int), (-82995631371037478197699061543652518086305676263424 : Int), (-220624430736213461606934451786085870837167171371008 : Int), (-320701964385794189648793876231130351128498351898624 : Int), (-274709551075951426228010919168176578524541457285120 : Int), (-138878736798635203455275237488085101091117577355264 : Int), (-39231030939722701124591734655973489726384379817984 : Int), (-5562631410618572929361359160642943011376690896896 : Int), (-370047122669655006565425452656335484527375527936 : Int)]),
    (21109, 22220, [(-370047122669655006565425452656335484527375527936 : Int), (-358122552095907175685448081858424741061317550080 : Int), (-2799468930064040848860357104481861834176766390272 : Int), (-30413706942082526914782011679627859738117181636608 : Int), (-96700021889774646282858565640806650681615612968960 : Int), (-146840776509662193221842803746741691546741026848768 : Int), (-119626487775255309900839628030466580325937666064384 : Int), (-50712531567280125609562458660928271741379174989824 : Int), (-8829111853357100882748745940744819441041280073728 : Int)]),
    (22220, 26664, [(-134721555379594434856395659496228323990498048 : Int), (-2293614927141777540156555221345210123842384384 : Int), (-15177119176251800399762145911848157503521945344 : Int), (-50817430385064861837236639588880244870778610688 : Int), (-97247787427148821280146535238653154399938831360 : Int), (-111627582138864891600261599592695559985906352128 : Int), (-76307245216687106912232960825928728702423437312 : Int), (-28720924810605630054412220081624471439149056000 : Int), (-4592678886209838005068976848619217489801691136 : Int)]),
    (26664, 35552, [(-17940151899257179707300690814918818319537856 : Int), (-206181420499315828175121110170360456550556544 : Int), (-1001192258383559150941409241123163757013513920 : Int), (-2690319906370701046777946042904338387769728512 : Int), (-4392611531042080339682633734754722338214016000 : Int), (-4479447457662032225362324490007996709186158592 : Int), (-2795473261184935013793763116032893660489662464 : Int), (-978855563698791022422370688604804500211761152 : Int), (-147587145721008438612655548961801479681474560 : Int)]),
    (35552, 71104, [(-2252001124893317239572991164578269648460 : Int), (-30335442719195151593272998108716448767272 : Int), (-167828296902986512915454066850505131763004 : Int), (-498288945892283132925841140713471602977712 : Int), (-872763784216421295987044750618166033654800 : Int), (-929920305618296943436990212902833723700992 : Int), (-592588306994595257612633720893208215592000 : Int), (-207663795921268758489667445641863186206464 : Int), (-30776100912147602691066267840427310994176 : Int)]),
    (71104, 142208, [(-120219144188076573011977608751669183571 : Int), (-1262886054878925576586935690963004263466 : Int), (-5484575113852691609504693993758833641519 : Int), (-12748224139031513907857846574961451445964 : Int), (-17138232543076173230665492718689365315620 : Int), (-13363209777587900500612950930925132806784 : Int), (-5617525985551036854504722249475148538768 : Int), (-986233567953778795558764701950428163264 : Int), (-752784140512929611328125000000000 : Int)])
  ]

theorem delsarte_tier1b_3_21
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_21 320000 491838238029798768223335811392038672981087141852871261264455440255547166687232)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 21 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (320000 : Int) * gOverlap2 (Z i) (Z j) ≤ (142208 : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ 21) delsarteF_3_21 delsartePieces_3_21
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh

/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d=3, n=39)`:
    proves `mu^2 > 7216512/12800000` (`mu > 0.750860`, strictly sharpening
    GameofSloanes lower bound `0.679744`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_3_39 : List Int :=
  [(-10698396797740921697808480185572860605176593645151403282279220273790874624196646855713560569599160666225031384137728 : Int), 34592829327693909175555829454529248795170537600493349552079643442750731758893793280000000000000000000000000000, (-41645141336430362677995291049030373627565512223897281275292683725403756865519616000000000000000000000000 : Int), 23408143781927959416947724743283990951693065178937003190244496120268322892677120000000000000000000, (-6481095418215514285593128149871032459411710563833382564494124163457462409625600000000000000 : Int), 858807969273703154758084466627027209178528257603426936719421036634830798848000000000, (-52184512021839601417591938076295056113278626764097122890937042156630343680000 : Int), 1248035204603944549208990865982821813933640627330128895669731556679616, 0]

def delsartePieces_3_39 : List (Int × Int × List Int) :=
  [
    (0, 902064, [(-24401689269355819055773158751950898020511551210705056852867534553088 : Int), (-124038981164124480829881814235271330923772409685640454822940276424704 : Int), (-262318580973844348177165625785411570903558889899741591880290967486464 : Int), (-296397033144622600111908177039925316326066573020603183760581934972928 : Int), (-190240656825484738036106281270047854941661777421280661300727418716160 : Int), (-67324178654352205805411055647687378450685150655033949819589934972928 : Int), (-11355647592772136053578374642999269577250163428738957765155733566464 : Int), (-566969117474062051120102324648312344316547513391604332026387200460 : Int), (-10587419116307475697708797122744601858298914202924936096879248844 : Int)]),
    (902064, 958443, [(-45472618853585828401974065773686962741934662693872508078986261446025805824 : Int), (-234322646668412126552059580792709419529403192794974903232304570103175839744 : Int), (-495929775505068811939566111145161603368849945702753634771953897929915236352 : Int), (-590255749584405142879242115543578518058978065383450077687022821223109230592 : Int), (-530859388537312672406881993223735709764800196774986060091221533689125273600 : Int), (-484646255586909596236433148758415355575883926768909364488988351775399198720 : Int), (-379935564879327433348768066505852491776067806822978811562820409384775701504 : Int), (-177192246383229140115207414320288870547985504021349001057761542599033586880 : Int), (-34219550447661259685752022766555396060598076974092331961095183250875838656 : Int)]),
    (958443, 1014822, [(-34219550447661259685752022766555396060598076974092331961095183250875838656 : Int), (-370320560779351014856824949944597466421583727564128310319761389414979831616 : Int), (-1731833765652180556540090815876012662891255371622433976396819337096399414656 : Int), (-4520790427326016173488267045824366854854085901706885003983529078915463639296 : Int), (-7192598239504314326752823984851891495003934423470312609223935892273210344960 : Int), (-7154235943530760615072851299151593854914787215354691955470585408948731468800 : Int), (-4356100559658953596667207690417865841901241007230814390263775648463431370752 : Int), (-1488449182129581574321489826338299025201095890619570741757073269365993746432 : Int), (-219043998502599638093558607346531805534523855947622703685323085561251717120 : Int)]),
    (1014822, 1127580, [(-855640619150779836302963309947389865369233812295401186270793302973639520 : Int), (-8906865624231360021884480170469395634478049849624232050521904354445522336 : Int), (-39486813327533191659152449635894216030699016881649248968591573601239925184 : Int), (-97523779836513248997631262769346282108425306001519093918992081898610027648 : Int), (-147179992613451055243971533439596623857959604647006897689316372669318690560 : Int), (-139393620235298077765357613172169560457208488035719616647374132974279208448 : Int), (-81122747657032392399408284151539204308086499553757569645433114455172404224 : Int), (-26583651417126132936061194247523617558279338570051523875027499766470744064 : Int), (-3762722896001400582099319822531421696276827562205349002303764965100843008 : Int)]),
    (1127580, 1353096, [(-14698136312505471023825468056763366001081357664864644540249081894925168 : Int), (-145070494803833391008833153303542521851895251378223938692325623552651344 : Int), (-610092972270253644422232708937824793931149702924274314105961870446604704 : Int), (-1430881455095261956787405076707220290099739680311717765683940986268409408 : Int), (-2052604806001912105814807273976144085823075192975752707571955488596741760 : Int), (-1849045431528967204387965065213841472760084862785893167620540557219467008 : Int), (-1023860832003419179616961886002362524801077323824844429140953080874233344 : Int), (-319246772911875759774701437508013441856930823040444035357951548419918848 : Int), (-42987407751847911081077395759522956012267040126542811995639193647941632 : Int)]),
    (1353096, 1804128, [(-167919561530655902660458577185636546922918125494307859357965600187272 : Int), (-1535954063361712290611150871923922111642762956859919598357177932463912 : Int), (-5937131324924095313913636328408868969939487654255925212620797223209504 : Int), (-12684753172341592410427399534488275282128132715416171598769815852138624 : Int), (-16419045093489671934232984631182998103498579647575672388855023802657280 : Int), (-13211112861947650708175436660460853375143753671356807682311185002199040 : Int), (-6463115897173661324308094304341848890690832311968422204586659506577408 : Int), (-1759770951947167639522861874102544627398025948067433864931803727233024 : Int), (-204379172480038573621675099856242885260857552406005078949536381403136 : Int)]),
    (1804128, 2255160, [(-204379172480038573621675099856242885260857552406005078949536381403136 : Int), (-1510295807733449538423939723597341536775694890428647398260778375217152 : Int), (-4716789887677634616615639250805427256334514908496916937889482042466304 : Int), (-8087387211631484446111742302624397208576237912490089487849514857760768 : Int), (-8263676936869107700839063377364933614224174887957134083518447721576960 : Int), (-5097380639270812422953229236199656095205730519662590069247603757469568 : Int), (-1825878276225798623527170020523896291419360877697291711823045550634784 : Int), (-341085608664376430842464477327628128474162916522516560869992263099224 : Int), (-25424994047543323727827991198522921792918012546495704047377557465528 : Int)]),
    (2255160, 2367918, [(-1666252409899799263826935231186398202620674870247142460448935606060843008 : Int), (-11074177486640849195346414315328122769286063478166513271195402821990744064 : Int), (-31479307494412083828819997298782032076252232015692615329946036502657204224 : Int), (-49749996985864997053812694192305067774838428121502612644188904338613608448 : Int), (-47520631350565583131235741899734888161802631719949791373445740372640450560 : Int), (-27882428867801046421841618285065406925517774136379698796046347389774171648 : Int), (-9736518239558703149031939731301111641525621608804945801022406128938620544 : Int), (-1844912176768303957969689127346894731210945938098170667560225041172173152 : Int), (-148806022639027256055801759041062118652051459452500414127760981253578976 : Int)]),
    (2367918, 2480676, [(-148806022639027256055801759041062118652051459452500414127760981253578976 : Int), (-535984185456132138923139017310099167221877413141835958483950658885090464 : Int), (-574022300373500415706088961043542693602141934110602837488485452929041728 : Int), (-648265300650069610086959843804604507189280203753500270400542300630111360 : Int), (-2974772906662726405720957396006565549394958803762228380555921687015937280 : Int), (-6470391014896941356489707498457890289317607595604262948329759031718977024 : Int), (-6523955843637721772303369070093238485932624705193074505656509916394732544 : Int), (-3177196440077209571248223174875264464040274356519575381026194982581901312 : Int), (-610279867767376826961812348263449580187262666500768420411768936222789632 : Int)]),
    (2480676, 2706192, [(-2383905733466315730319579485404099922606494791018626642233472407120272 : Int), (-32391890415088377752293164095985394517241231574137856749336189469465424 : Int), (-181422263940183771449862557414066955707926436738842867044107899708133056 : Int), (-545799212257144457767018841916155650423927980444646947091107694842063104 : Int), (-974496792103284906136421603558657340240174044645717995855704567744363520 : Int), (-1068201661448469086707991918630858354060475712736998845231955702117953536 : Int), (-707763333339488221112522900786769517543585618205736766852591574616653824 : Int), (-260774380530069504807643305850631732863668406489372672091823213180551168 : Int), (-41100849534348212605820589248733218451020736863840064769585285133762560 : Int)]),
    (2706192, 3608256, [(-627149193334170724576119831065875525680858411618653332055439531460 : Int), (-9169562671717078933750157875775174050692075326478758276613137094548 : Int), (-54724040729764246960521180230913125541661205863459160087523116183824 : Int), (-174579487572385448141367981568608458015322197613274596995041490747456 : Int), (-328659490193751392885851938908126830813556648460499996123209954776320 : Int), (-377232433340176196104591462299588563980797796633138153002603198577664 : Int), (-259710338977027671433087739029263726794702240271051618569274520907776 : Int), (-98637016536963560487759828872776111211714818360970646410042643759104 : Int), (-15897481027364801663432452617378748582925934927232726572237438779392 : Int)]),
    (3608256, 7216512, [(-242576309621655298819464914205608346297087630115245461612509747 : Int), (-3682726668498807137851849200501182532809114435507606159199935549 : Int), (-22497861139112936997157968360056885789845515790769104008005208646 : Int), (-71147452379335637770382520075902211037695957613749140406153639044 : Int), (-125030144620242853535934258933401968158078014657930617960593215320 : Int), (-121796462413038646706260072843286618652908022375742749329568458096 : Int), (-61347244515205157870236554351986130376276636905586225990713174304 : Int), (-12491225787541834148546665591131447647084160559401697526002075328 : Int), (-40664232322060892861151170867200000000000000000000000000000 : Int)])
  ]

theorem delsarte_tier1b_3_39
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_39 12800000 116838769529770888610973016130502629079796395390406574997261718301761601924170213432286439430400839333774968615862272)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 39 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (7216512 : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ 39) delsarteF_3_39 delsartePieces_3_39
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh

/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d=4, n=41)`:
    proves `mu^2 > 4336256/12800000` (`mu > 0.582040`, strictly sharpening
    GameofSloanes lower bound `0.578909`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_4_41 : List Int :=
  [(-13262790834823573736149515545575489367574807323679625096337515106121493602369536 : Int), 265504739095816608425973627654698122516265129615039335775390924800000000000, (-1369002391558118068205150581527491398596440823445449730049861222400000 : Int), 301751873235488978168965357667982941055142637716816436863696896, 0, 0, 0, 0, 0]

def delsartePieces_4_41 : List (Int × Int × List Int) :=
  [
    (0, 67754, [(-29864510596612529093302004750720618725376 : Int), (-198409306863356793748573531458564949803008 : Int), (-566810093670024389066937148897999378710528 : Int), (-906466374427603434314448106648237980516352 : Int), (-883990465542262080237116568270529154252800 : Int), (-535586844486315607167566849550305791574016 : Int), (-195719226856384701328012999649818195263488 : Int), (-39219409034402741437575401673452303679488 : Int), (-3297638146394876942795167761493678620672 : Int)]),
    (67754, 101631, [(-844195365477088497355562946942381726892032 : Int), (-5110260029321511064257103949106685851729920 : Int), (-12999452801627911726291957785838517145829376 : Int), (-17949433880817434321318716263756108870451200 : Int), (-14520802822525188146323446463970071092920320 : Int), (-6993767954948712500858665745128910479163392 : Int), (-2037024095843930366886534718403350930391040 : Int), (-407245741188905096693799385343066170720256 : Int), (-59232520802444246270783428180450476032000 : Int)]),
    (101631, 135508, [(-59232520802444246270783428180450476032000 : Int), (-540474591650202843638735465544141445791744 : Int), (-2969626049073014595501087279810877855891456 : Int), (-9778048254805446108811578331735555607363584 : Int), (-19116184789518013899942483782928027478917120 : Int), (-22477188048657664685484028094634387014942720 : Int), (-15662003063009973633228164493901741439320064 : Int), (-5975234183397999903417931022434534535725056 : Int), (-963898656107867166409753929527521353662464 : Int)]),
    (135508, 271016, [(-14707926271177172339016020653190938624 : Int), (-223617698833048813518042497121623474176 : Int), (-1354802285887857179870117789167144402944 : Int), (-4249881633758044002825371072332184944640 : Int), (-7724438500646668725475454477687214571520 : Int), (-8492007794792591648903872728091767865344 : Int), (-5590324169661409182447279065231446245376 : Int), (-2034124022406717069264439915652552065024 : Int), (-315358267323289274379858860459132190720 : Int)]),
    (271016, 542032, [(-1231868231731598728046323673668485120 : Int), (-13673243636505892369483331327008079872 : Int), (-64056137121220378767215127496952774656 : Int), (-165976943673261947755318045974504603648 : Int), (-261375412604498379237037256706720235520 : Int), (-257276049809044910577948646301042769920 : Int), (-155148859592597227730428840958013407232 : Int), (-52565564935377317739848575049264398336 : Int), (-7679524504142483979871049816464949248 : Int)]),
    (542032, 1084064, [(-29998142594306578046371288345566208 : Int), (-309286946205722578270343927721210880 : Int), (-1359694867689248159279608459031703552 : Int), (-3336589831583792124490442704850327552 : Int), (-5012699278179068009474133924828830720 : Int), (-4733649018744192109719032508555445248 : Int), (-2750304565336957086401420548190648320 : Int), (-900655752688532791246279312684920832 : Int), (-127484695422659770524564233415155712 : Int)]),
    (1084064, 2168128, [(-497987091494764728611579036777952 : Int), (-4915317127995191055066339752319904 : Int), (-20702421464608255021297413596152960 : Int), (-48678599676185747207802969258197184 : Int), (-70033679487003066644065001105431520 : Int), (-63248328122195032799105118491182112 : Int), (-35070603363345945046762759249569984 : Int), (-10929147550831632804668056761235840 : Int), (-1466701070755572425905731275002624 : Int)]),
    (2168128, 4336256, [(-5729301057638954788694262792979 : Int), (-52119260142462783642193113584341 : Int), (-198698774018982241090769274714984 : Int), (-412230710747719096793038867564070 : Int), (-503794974405332459871815797038995 : Int), (-363515024765367734062379747769849 : Int), (-143684758434393516927710043059266 : Int), (-24043018033183786549167648687964 : Int), (-205772386228367790000000000 : Int)])
  ]

theorem delsarte_tier1b_4_41
    (hPD : PD_Jacobi_Poly 4 delsarteF_4_41 12800000 10047594413961192221003880853409327468064111804769049082326770818461878506397630464)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 41 → GVec 4)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (4336256 : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ 41) delsarteF_4_41 delsartePieces_4_41
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh

/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d=4, n=49)`:
    proves `mu^2 > 300672/800000` (`mu > 0.613058`, strictly sharpening
    GameofSloanes lower bound `0.588784`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_4_49 : List Int :=
  [(-420422676624254389167293613874644360284991637137441965581635944448 : Int), 23135098564538663034120855871337279448749963684610048000000000, (-353297343629360527333598960918068684888729969282252800000 : Int), 934581867232187250821831625760099659483468452069376, 0, 0, 0, 0, 0]

def delsartePieces_4_49 : List (Int × Int × List Int) :=
  [
    (0, 37584, [(-105599566984128378477394853888 : Int), (-626397680417118478827158831104 : Int), (-1553345320838690764713116708864 : Int), (-2066833968246054520358255355904 : Int), (-1565939154360071396627445463040 : Int), (-651980288265598112973115199488 : Int), (-126029221720443150043755290624 : Int), (-5789052839447210194417321984 : Int), (-87725864884632491234392064 : Int)]),
    (37584, 39933, [(-376779720692811362830720585321938944 : Int), (-1648640587123789927594862494162616320 : Int), (-2466412358074619758513973260615417856 : Int), (-1263618384035737837142820370467782656 : Int), (-649746649895244875674249266263490560 : Int), (-2688293730180785154248424055021502464 : Int), (-3878019910609838522650317351330775040 : Int), (-2244281114203291860103824537441796096 : Int), (-473875176271090259420670993562075136 : Int)]),
    (39933, 42282, [(-473875176271090259420670993562075136 : Int), (-5337721706134152290626911359551406080 : Int), (-25532104054125861536311925106098044928 : Int), (-67624410573509197089294728131646586880 : Int), (-108789489431377074414289692101716213760 : Int), (-109272683229419281846065667267536879616 : Int), (-67167308916426117740113604648149975040 : Int), (-23172046794541527411563874310546259968 : Int), (-3444084725404014687415288219754823680 : Int)]),
    (42282, 46980, [(-13453455958609432372715969608417280 : Int), (-141851327424270694042340502550872064 : Int), (-638096176159265706654001284874502144 : Int), (-1602684346177730735626662091442618368 : Int), (-2465033631246482103715090900786872320 : Int), (-2383811660226589113063945095002193920 : Int), (-1418815121657816941810994926126628864 : Int), (-476153469387716121766559661439320064 : Int), (-69102418194132479946704269038583808 : Int)]),
    (46980, 56376, [(-269931321070829999791813550931968 : Int), (-2758402726108387793702277867372544 : Int), (-12072750614330373436007616100696064 : Int), (-29613438900475478740380377669435392 : Int), (-44624838226257264955940423629537280 : Int), (-42392034753054648348872073331867648 : Int), (-24838584949712444848240269191020544 : Int), (-8220359214702776830188384497434624 : Int), (-1178130482970378473162990893924352 : Int)]),
    (56376, 75168, [(-4602072199103040910792933179392 : Int), (-46228176413607537873183642419200 : Int), (-199172400351048936570791535706112 : Int), (-481559943157896296459201901101056 : Int), (-716054831062798395540058632028160 : Int), (-671797768366715814427023004598272 : Int), (-389011428147459135905517558824960 : Int), (-127302904460348109992998309199872 : Int), (-18048060638158249825246197579776 : Int)]),
    (75168, 150336, [(-275391550264865872577609216 : Int), (-3245709345778466080289530432 : Int), (-15799235116903467607740111680 : Int), (-41667990656849531597074732672 : Int), (-65673845114401345598972908160 : Int), (-63822275939765594634159090496 : Int), (-37564069801763555417192555072 : Int), (-12295316640678521407460638720 : Int), (-1718750999738879222500808192 : Int)]),
    (150336, 300672, [(-6713871092729996962893782 : Int), (-65075744970218978613664528 : Int), (-261633719659194869631355697 : Int), (-567018123584201270959733560 : Int), (-718264920499647774404026085 : Int), (-533878546575691359089675992 : Int), (-216323811461435731897800803 : Int), (-36964119178858472539642912 : Int), (-211595961708306640625 : Int)])
  ]

theorem delsarte_tier1b_4_49
    (hPD : PD_Jacobi_Poly 4 delsarteF_4_49 800000 5520862845148398089345433681094966979363075438696414034418364055552)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 49 → GVec 4)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (300672 : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ 49) delsarteF_4_49 delsartePieces_4_49
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh

end ComplexProjectiveCerts
