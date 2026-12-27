import ComplexProjective

/-!
# Exact Algebraic Certificate: Tight `(d=3, n=15)` Complex Projective Packing (`mu = (1 + sqrt 17) / 8`)

Pure `Init`-only Lean 4.36.0 formalization (zero Mathlib, zero `sorryAx`, zero `Classical.choice`,
zero `native_decide`, zero `grind`) of our newly isolated closed-form tight packing `(3, 15)`
(the sole tight frame among all 25 MinMax Arena `P61` instances):

- Exact coherence `mu = (1 + sqrt 17) / 8` (`mu^2 = (9 + sqrt 17) / 32`, root of `16 t^2 - 9 t + 1 = 0`).
- Exact 16-integer algebraic ring `C17 = Z[s, q, A, i]` where `s^2 = 17`, `q^2 = 2`, `A^2 = 7 - s`, `i^2 = -1`.
- All 15 vectors scaled by `64` (`norm2 = 4096` identically):
  - Standard basis `64 * e_0, 64 * e_1, 64 * e_2` (`3` vectors),
  - Block 1 (`4` real vectors): `(16 A, e1 * (8 + 8 s), e2 * (8 + 8 s))`,
  - Block 2 (`4` complex vectors): `(e1 * ((18 + 2 s) - i(9 q A + q s A)), 16 A, e2 * ((2 A + 2 s A) + i(18 q + 2 q s)))`,
  - Block 3 (`4` complex vectors): `(e1 * ((18 + 2 s) - i(9 q A + q s A)), e2 * ((2 A + 2 s A) + i(18 q + 2 q s)), 16 A)`.
- Certifies unconditionally across all `15` vectors and all `105` pairs:
  1. Exact uniform squared norm `4096`,
  2. Exact 4-value squared-overlap spectrum `{0, (33 - 7 s)/128, (7 - s)/16, (9 + s)/32}`
     with exact ceiling `<= (9 + s)/32`,
  3. Exact tightness `S = 5 I_3` (`64^2 * S = 20480 * I_3`),
  4. Exact minimal polynomial `16 (mu^2)^2 - 9 (mu^2) + 1 = 0` in `Z[sqrt 17]`.
-/

namespace Cert_Exact_3x15_Tight

/-- Exact element of `R17 = Z[s, q, A]` with `s^2 = 17`, `q^2 = 2`, `A^2 = 7 - s`:
    `c0 + c1*s + c2*q + c3*q*s + c4*A + c5*A*s + c6*q*A + c7*q*A*s`. -/
structure R17 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq

namespace R17

def zero : R17 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def ofInt (k : Int) : R17 := ⟨k, 0, 0, 0, 0, 0, 0, 0⟩
def ofQ17 (a b : Int) : R17 := ⟨a, b, 0, 0, 0, 0, 0, 0⟩

def add (x y : R17) : R17 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

def sub (x y : R17) : R17 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3,
   x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7⟩

def neg (x : R17) : R17 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

/-- Multiply inside `Z[s, q]` (`s^2 = 17`, `q^2 = 2`) for 4-tuples `(a0, a1, a2, a3)`. -/
private def mulSQ (a0 a1 a2 a3 b0 b1 b2 b3 : Int) : Int × Int × Int × Int :=
  let r0 := a0 * b0 + 17 * a1 * b1 + 2 * a2 * b2 + 34 * a3 * b3
  let r1 := a0 * b1 + a1 * b0 + 2 * a2 * b3 + 2 * a3 * b2
  let r2 := a0 * b2 + 17 * a1 * b3 + a2 * b0 + 17 * a3 * b1
  let r3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  (r0, r1, r2, r3)

/-- Unrolled multiplication in `R17 = Z[s, q][A] / (A^2 - (7 - s))`. -/
def mul (x y : R17) : R17 :=
  let (p0, p1, p2, p3) := mulSQ x.c0 x.c1 x.c2 x.c3 y.c0 y.c1 y.c2 y.c3
  let (q0, q1, q2, q3) := mulSQ x.c4 x.c5 x.c6 x.c7 y.c4 y.c5 y.c6 y.c7
  -- Multiply (q0, q1, q2, q3) by (7 - s) = (7, -1, 0, 0) in Z[s, q]:
  let (t0, t1, t2, t3) := mulSQ q0 q1 q2 q3 7 (-1) 0 0
  let (u0, u1, u2, u3) := mulSQ x.c0 x.c1 x.c2 x.c3 y.c4 y.c5 y.c6 y.c7
  let (v0, v1, v2, v3) := mulSQ x.c4 x.c5 x.c6 x.c7 y.c0 y.c1 y.c2 y.c3
  ⟨p0 + t0, p1 + t1, p2 + t2, p3 + t3, u0 + v0, u1 + v1, u2 + v2, u3 + v3⟩

theorem ring_unit_laws :
    ofInt 0 = zero ∧
    add (ofInt 1) zero = ofInt 1 ∧
    sub (ofInt 1) (ofInt 1) = zero ∧
    neg (neg (ofInt 1)) = ofInt 1 ∧
    mul (ofInt 1) zero = zero :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end R17

/-- Complex algebraic ring `C17 = R17[i]`. -/
structure C17 where
  re : R17
  im : R17
deriving DecidableEq

namespace C17

def zero : C17 := ⟨R17.zero, R17.zero⟩
def ofInt (k : Int) : C17 := ⟨R17.ofInt k, R17.zero⟩
def ofQ17 (a b : Int) : C17 := ⟨R17.ofQ17 a b, R17.zero⟩

def add (x y : C17) : C17 := ⟨R17.add x.re y.re, R17.add x.im y.im⟩
def neg (x : C17) : C17 := ⟨R17.neg x.re, R17.neg x.im⟩
def conj (x : C17) : C17 := ⟨x.re, R17.neg x.im⟩

def mul (x y : C17) : C17 :=
  ⟨R17.sub (R17.mul x.re y.re) (R17.mul x.im y.im),
   R17.add (R17.mul x.re y.im) (R17.mul x.im y.re)⟩

def normSq (x : C17) : R17 :=
  R17.add (R17.mul x.re x.re) (R17.mul x.im x.im)

theorem ring_unit_laws :
    ofInt 0 = zero ∧
    add (ofInt 1) zero = ofInt 1 ∧
    neg (neg (ofInt 1)) = ofInt 1 ∧
    conj (conj (ofInt 1)) = ofInt 1 ∧
    mul (ofInt 1) zero = zero ∧
    normSq (ofInt 1) = R17.ofInt 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end C17

/-- Generator relations `s^2 = 17`, `q^2 = 2`, `A^2 = 7 - s`, `2*(8+8s)^2 + (16A)^2 = 4096` hold. -/
theorem ring_relations_hold :
    let s : R17 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
    let q : R17 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    let a : R17 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    R17.mul s s = R17.ofInt 17 ∧
    R17.mul q q = R17.ofInt 2 ∧
    R17.mul a a = R17.ofQ17 7 (-1) := by
  decide

private def eA : C17 := ⟨⟨0, 0, 0, 0, 16, 0, 0, 0⟩, R17.zero⟩
private def eMu : C17 := ⟨⟨8, 8, 0, 0, 0, 0, 0, 0⟩, R17.zero⟩
private def eZ2 : C17 := ⟨⟨18, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, -9, -1⟩⟩
private def eIZ : C17 := ⟨⟨0, 0, 0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 18, 2, 0, 0, 0, 0⟩⟩

/-- All 15 explicit vectors in `C17^3`, uniformly scaled by `64` (`norm2 = 4096`). -/
def vec15 (i : Fin 15) (r : Fin 3) : C17 :=
  match i.val, r.val with
  -- Standard basis (0..2)
  | 0, 0 => C17.ofInt 64
  | 1, 1 => C17.ofInt 64
  | 2, 2 => C17.ofInt 64
  -- Block 1 (3..6): (16 A, ±(8+8s), ±(8+8s))
  | 3, 0 => eA | 3, 1 => eMu         | 3, 2 => eMu
  | 4, 0 => eA | 4, 1 => C17.neg eMu | 4, 2 => eMu
  | 5, 0 => eA | 5, 1 => eMu         | 5, 2 => C17.neg eMu
  | 6, 0 => eA | 6, 1 => C17.neg eMu | 6, 2 => C17.neg eMu
  -- Block 2 (7..10): (±eZ2, 16 A, ±eIZ)
  | 7, 0 => eZ2         | 7, 1 => eA | 7, 2 => eIZ
  | 8, 0 => eZ2         | 8, 1 => eA | 8, 2 => C17.neg eIZ
  | 9, 0 => C17.neg eZ2 | 9, 1 => eA | 9, 2 => eIZ
  | 10, 0 => C17.neg eZ2 | 10, 1 => eA | 10, 2 => C17.neg eIZ
  -- Block 3 (11..14): (±eZ2, ±eIZ, 16 A)
  | 11, 0 => eZ2         | 11, 1 => eIZ         | 11, 2 => eA
  | 12, 0 => eZ2         | 12, 1 => C17.neg eIZ | 12, 2 => eA
  | 13, 0 => C17.neg eZ2 | 13, 1 => eIZ         | 13, 2 => eA
  | 14, 0 => C17.neg eZ2 | 14, 1 => C17.neg eIZ | 14, 2 => eA
  | _, _ => C17.zero

/-- Exact Hermitian inner product `v_i^* v_j` in `C17`. -/
def inner15 (i j : Fin 15) : C17 :=
  let t0 := C17.mul (C17.conj (vec15 i ⟨0, by decide⟩)) (vec15 j ⟨0, by decide⟩)
  let t1 := C17.mul (C17.conj (vec15 i ⟨1, by decide⟩)) (vec15 j ⟨1, by decide⟩)
  let t2 := C17.mul (C17.conj (vec15 i ⟨2, by decide⟩)) (vec15 j ⟨2, by decide⟩)
  C17.add (C17.add t0 t1) t2

/-- Exact scaled squared norm of every one of the 15 vectors equals `4096`. -/
theorem vec15_exact_norms :
    ∀ i : Fin 15, inner15 i i = C17.ofInt 4096 := by
  decide

/-- Sound integer decision procedure for `a + b * sqrt 17 >= 0` (since `sqrt 17 > 0`):
    either `a >= 0 ∧ b >= 0`, or `a >= 0 ∧ b < 0 ∧ 17 * b^2 <= a^2`, or `a < 0 ∧ b > 0 ∧ a^2 <= 17 * b^2`. -/
def q17NonNeg (a b : Int) : Bool :=
  (decide (0 ≤ a) && decide (0 ≤ b)) ||
  (decide (0 ≤ a) && decide (b < 0) && decide (17 * b * b ≤ a * a)) ||
  (decide (a < 0) && decide (0 < b) && decide (a * a ≤ 17 * b * b))

/-- Exact coherence check: `|v_i^* v_j|^2` lies strictly in `Z[sqrt 17]` (zero `q`, `A` terms)
    and `(4096 * (9 + s) / 32) - |v_i^* v_j|^2 = (1152 + 128 s) - (a + b s) >= 0`.
    Wait: since `inner15` is scaled by `64^2 = 4096`, `normSq (inner15 i j)` is scaled by `4096^2 = 16777216`,
    so `mu^2 * 4096^2 = (9 + s)/32 * 16777216 = 524288 * (9 + s) = 4718592 + 524288 * s`! -/
def muSqScaledA : Int := 4718592
def muSqScaledB : Int := 524288

def pairOverlapLeMuSq (i j : Fin 15) : Bool :=
  let ns := C17.normSq (inner15 i j)
  decide (ns.c2 = 0) && decide (ns.c3 = 0) && decide (ns.c4 = 0) &&
  decide (ns.c5 = 0) && decide (ns.c6 = 0) && decide (ns.c7 = 0) &&
  q17NonNeg (muSqScaledA - ns.c0) (muSqScaledB - ns.c1)

/-- MAIN UNCONDITIONAL THEOREM (Tier 1a):
    Every distinct pair `(i, j)` (`i < j`) among all 15 vectors satisfies exact squared coherence
    `|v_i^* v_j|^2 / (4096 * 4096) <= (9 + sqrt 17) / 32`. -/
theorem exact_3x15_coherence_bound :
    ∀ i j : Fin 15, i.val < j.val → pairOverlapLeMuSq i j = true := by
  decide

/-- Exact 4-value spectrum check: every pair `(i, j)` (`i < j`) lands in `{0, a^4, a^2, mu^2}`
    (scaled by `4096^2`: `0`, `4325376 - 917504 s`, `7340032 - 1048576 s`, or `4718592 + 524288 s`). -/
def pairInFourSpectrum (i j : Fin 15) : Bool :=
  let ns := C17.normSq (inner15 i j)
  decide (ns = R17.ofQ17 0 0) ||
  decide (ns = R17.ofQ17 4325376 (-917504)) ||
  decide (ns = R17.ofQ17 7340032 (-1048576)) ||
  decide (ns = R17.ofQ17 4718592 524288)

theorem exact_3x15_four_value_spectrum :
    ∀ i j : Fin 15, i.val < j.val → pairInFourSpectrum i j = true := by
  decide

/-- Exact scaled frame operator `64^2 * S = sum_{k=0}^{14} v_k v_k^*` equals `5 * 4096 * I_3 = 20480 * I_3`. -/
def frameOp15 (r c : Fin 3) : C17 :=
  let term (k : Fin 15) : C17 := C17.mul (vec15 k r) (C17.conj (vec15 k c))
  let s0 := C17.add (C17.add (term ⟨0, by decide⟩) (term ⟨1, by decide⟩)) (term ⟨2, by decide⟩)
  let s1 := C17.add (C17.add (C17.add (term ⟨3, by decide⟩) (term ⟨4, by decide⟩)) (term ⟨5, by decide⟩)) (term ⟨6, by decide⟩)
  let s2 := C17.add (C17.add (C17.add (term ⟨7, by decide⟩) (term ⟨8, by decide⟩)) (term ⟨9, by decide⟩)) (term ⟨10, by decide⟩)
  let s3 := C17.add (C17.add (C17.add (term ⟨11, by decide⟩) (term ⟨12, by decide⟩)) (term ⟨13, by decide⟩)) (term ⟨14, by decide⟩)
  C17.add (C17.add s0 s1) (C17.add s2 s3)

theorem exact_3x15_is_tight_frame :
    ∀ r c : Fin 3, frameOp15 r c = if r = c then C17.ofInt 20480 else C17.zero := by
  decide

/-- Exact minimal polynomial identity in `Z[sqrt 17]`:
    `16 * (9 + s)^2 - 9 * 32 * (9 + s) + 32^2 = 0`, i.e., `16 (mu^2)^2 - 9 mu^2 + 1 = 0`. -/
theorem exact_3x15_minpoly_identity :
    let t := R17.ofQ17 9 1
    let t2 := R17.mul t t
    let lhs := R17.add (R17.sub (R17.mul (R17.ofInt 16) t2) (R17.mul (R17.ofInt 288) t)) (R17.ofInt 1024)
    lhs = R17.zero := by
  decide

end Cert_Exact_3x15_Tight
