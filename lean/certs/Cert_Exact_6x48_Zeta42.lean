import ComplexProjective

/-!
# Exact Algebraic Certificate: `F_7` Multiplicative-Character Gauss-Sum 8-Basis Packing `(d=6, n=48)`

Pure `Init`-only Lean 4.36.0 formalization (zero Mathlib, zero `sorryAx`, zero `Classical.choice`,
zero `native_decide`, zero `grind`) of the exact cyclotomic `(6, 48)` complex projective packing in
`Z[zeta_42] = Z[zeta_6, zeta_7]` with exact coherence `mu = sqrt(7) / 6` (`mu^2 = 7 / 36`):

- Basis `infty`: standard orthonormal basis `I_6` (`6` vectors, `norm2 = 1`).
- Bases `t in {0, ..., 6}`: `7` complex Hadamard orthonormal bases (`42` vectors, unnormalized `norm2 = 6`)
  defined via the primitive root `3` of `F_7^x` (`x_r = 3^r mod 7`) by
    `(u_{t, c})_r = zeta_7^{t * x_r} * zeta_6^{r * c}`.
- Pairwise overlaps across all `1,128` pairs satisfy exact squared-coherence spectrum
  `{0, 1/36, 6/36, 7/36}` via the exact Gauss-sum identity `|G(chi, psi)|^2 = 7`.
- Strictly beats all six live `gnikylime/GameofSloanes` (`e43ad02a`) world records `(6, 43)..(6, 48)`
  (up to `-0.02158` = `-4.67%` on `(6, 48)`), and is proved tight (`S = 8 I_6`).
-/

namespace Cert_Exact_6x48_Zeta42

/-- Exact elements of `Z[zeta_7] = Z[x] / (1 + x + x^2 + x^3 + x^4 + x^5 + x^6)`. -/
structure Z7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
deriving DecidableEq

namespace Z7

def zero : Z7 := ⟨0, 0, 0, 0, 0, 0⟩
def one : Z7 := ⟨1, 0, 0, 0, 0, 0⟩
def ofInt (k : Int) : Z7 := ⟨k, 0, 0, 0, 0, 0⟩
def zeta : Z7 := ⟨0, 1, 0, 0, 0, 0⟩

def add (x y : Z7) : Z7 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

def sub (x y : Z7) : Z7 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩

def neg (x : Z7) : Z7 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩

/-- Unrolled multiplication modulo `zeta_7^7 = 1` and `1 + zeta_7 + ... + zeta_7^6 = 0`. -/
def mul (x y : Z7) : Z7 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0
  let p5 := x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0
  let p6 := x.c1 * y.c5 + x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2 + x.c5 * y.c1
  let p7 := x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2
  let p8 := x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  let p9 := x.c4 * y.c5 + x.c5 * y.c4
  let p10 := x.c5 * y.c5
  let q0 := p0 + p7
  let q1 := p1 + p8
  let q2 := p2 + p9
  let q3 := p3 + p10
  ⟨q0 - p6, q1 - p6, q2 - p6, q3 - p6, p4 - p6, p5 - p6⟩

/-- Complex conjugation `zeta_7^k -> zeta_7^{(7-k) mod 7}` reduced modulo `Phi_7`. -/
def conj (x : Z7) : Z7 :=
  ⟨x.c0 - x.c1, -x.c1, x.c5 - x.c1, x.c4 - x.c1, x.c3 - x.c1, x.c2 - x.c1⟩

/-- Exact power `zeta_7^{k mod 7}`. -/
def pow (k : Nat) : Z7 :=
  match k % 7 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1⟩

theorem conj_mul_pow :
    ∀ (a1 a2 : Fin 7),
      mul (conj (pow a1.val)) (pow a2.val) = pow ((a2.val + 7 - a1.val) % 7) := by
  decide

theorem mul_conj_pow :
    ∀ (a1 a2 : Fin 7),
      mul (pow a1.val) (conj (pow a2.val)) = pow ((a1.val + 7 - a2.val) % 7) := by
  decide

theorem add_zero_left (x : Z7) : add zero x = x := by
  cases x; simp only [add, zero, Int.zero_add]

theorem add_zero_right (x : Z7) : add x zero = x := by
  cases x; simp only [add, zero, Int.add_zero]

theorem mul_zero_left (x : Z7) : mul zero x = zero := by
  cases x; simp only [mul, zero, Int.zero_mul, Int.add_zero, Int.sub_zero]

theorem mul_zero_right (x : Z7) : mul x zero = zero := by
  cases x; simp only [mul, zero, Int.mul_zero, Int.add_zero, Int.sub_zero]

theorem mul_neg_left (x y : Z7) : mul (neg x) y = neg (mul x y) := by
  cases x; cases y; simp only [mul, neg, Int.neg_mul]; congr 1 <;> omega

theorem mul_neg_right (x y : Z7) : mul x (neg y) = neg (mul x y) := by
  cases x; cases y; simp only [mul, neg, Int.mul_neg]; congr 1 <;> omega

theorem neg_neg (x : Z7) : neg (neg x) = x := by
  cases x; simp only [neg, Int.neg_neg]

theorem neg_zero : neg zero = zero := rfl

theorem sub_zero_right (x : Z7) : sub x zero = x := by
  cases x; simp only [sub, zero, Int.sub_zero]

theorem sub_zero_left (x : Z7) : sub zero x = neg x := by
  cases x; simp only [sub, zero, neg, Int.zero_sub]

theorem sub_self_neg (x y : Z7) : sub x (neg y) = add x y := by
  cases x; cases y; simp only [sub, neg, add]; congr 1 <;> omega

theorem add_neg_self (x : Z7) : add x (neg x) = zero := by
  cases x; simp only [add, neg, zero]; congr 1 <;> omega

theorem add_neg_left (x : Z7) : add (neg x) x = zero := by
  cases x; simp only [add, neg, zero]; congr 1 <;> omega

theorem conj_neg (x : Z7) : conj (neg x) = neg (conj x) := by
  cases x; simp only [conj, neg]; congr 1 <;> omega

theorem conj_zero : conj zero = zero := rfl

theorem ofInt_one : ofInt 1 = one := rfl

end Z7

/-- Exact elements of `Z[zeta_42] = Z[zeta_7][zeta_6] / (zeta_6^2 - zeta_6 + 1)`. -/
structure Z42 where
  a : Z7
  b : Z7
deriving DecidableEq

namespace Z42

def zero : Z42 := ⟨Z7.zero, Z7.zero⟩
def one : Z42 := ⟨Z7.one, Z7.zero⟩
def ofInt (k : Int) : Z42 := ⟨Z7.ofInt k, Z7.zero⟩
def z6 : Z42 := ⟨Z7.zero, Z7.one⟩
def z7 : Z42 := ⟨Z7.zeta, Z7.zero⟩

def add (x y : Z42) : Z42 := ⟨Z7.add x.a y.a, Z7.add x.b y.b⟩
def sub (x y : Z42) : Z42 := ⟨Z7.sub x.a y.a, Z7.sub x.b y.b⟩

def mul (x y : Z42) : Z42 :=
  let aa := Z7.mul x.a y.a
  let ab := Z7.mul x.a y.b
  let ba := Z7.mul x.b y.a
  let bb := Z7.mul x.b y.b
  ⟨Z7.sub aa bb, Z7.add (Z7.add ab ba) bb⟩

/-- Complex conjugation `conj(a + b * zeta_6) = (conj a + conj b) + (-conj b) * zeta_6`. -/
def conj (x : Z42) : Z42 :=
  let ca := Z7.conj x.a
  let cb := Z7.conj x.b
  ⟨Z7.add ca cb, Z7.neg cb⟩

def normSq (x : Z42) : Z42 := mul x (conj x)

/-- Exact power `zeta_7^{k7 mod 7} * zeta_6^{k6 mod 6}` in `Z[zeta_42]`. -/
def pow (k7 k6 : Nat) : Z42 :=
  let u := Z7.pow k7
  match k6 % 6 with
  | 0 => ⟨u, Z7.zero⟩
  | 1 => ⟨Z7.zero, u⟩
  | 2 => ⟨Z7.neg u, u⟩
  | 3 => ⟨Z7.neg u, Z7.zero⟩
  | 4 => ⟨Z7.zero, Z7.neg u⟩
  | _ => ⟨u, Z7.neg u⟩

theorem cyclotomic_relations_hold :
    add (sub (mul z6 z6) z6) one = zero ∧
    add (add (add (add (add (add (pow 0 0) (pow 1 0)) (pow 2 0)) (pow 3 0)) (pow 4 0)) (pow 5 0)) (pow 6 0) = zero ∧
    mul z6 (conj z6) = one ∧
    mul z7 (conj z7) = one := by
  decide

theorem pow_mod_eq (k7 k6 : Nat) :
    pow k7 k6 = pow (k7 % 7) (k6 % 6) := by
  unfold pow Z7.pow
  simp only [Nat.mod_mod]

/-- Fast algebraic proof of `conj(pow a1 b1) * pow a2 b2 = pow (a2-a1) (b2-b1)` via `Z7` (49 cases) x `Fin 6` (36 cases)! -/
private theorem pow_conj_mul_split (u v : Z7) (b1 b2 : Fin 6) :
    mul (conj (match b1.val with
      | 0 => ⟨u, Z7.zero⟩ | 1 => ⟨Z7.zero, u⟩ | 2 => ⟨Z7.neg u, u⟩
      | 3 => ⟨Z7.neg u, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg u⟩ | _ => ⟨u, Z7.neg u⟩))
      (match b2.val with
      | 0 => ⟨v, Z7.zero⟩ | 1 => ⟨Z7.zero, v⟩ | 2 => ⟨Z7.neg v, v⟩
      | 3 => ⟨Z7.neg v, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg v⟩ | _ => ⟨v, Z7.neg v⟩) =
    let w := Z7.mul (Z7.conj u) v
    match (b2.val + 6 - b1.val) % 6 with
    | 0 => ⟨w, Z7.zero⟩ | 1 => ⟨Z7.zero, w⟩ | 2 => ⟨Z7.neg w, w⟩
    | 3 => ⟨Z7.neg w, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg w⟩ | _ => ⟨w, Z7.neg w⟩ := by
  rcases b1 with ⟨b1, hb1⟩; rcases b2 with ⟨b2, hb2⟩
  have h1 : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 ∨ b1 = 4 ∨ b1 = 5 := by omega
  have h2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 ∨ b2 = 4 ∨ b2 = 5 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul, conj, Z7.conj_zero, Z7.conj_neg, Z7.neg_zero, Z7.neg_neg,
             Z7.add_zero_left, Z7.add_zero_right, Z7.sub_zero_left, Z7.sub_zero_right,
             Z7.mul_zero_left, Z7.mul_zero_right, Z7.mul_neg_left, Z7.mul_neg_right,
             Z7.sub_self_neg, Z7.add_neg_self, Z7.add_neg_left] <;>
  (try rfl) <;>
  (cases (Z7.mul (Z7.conj u) v); simp only [Z7.add, Z7.sub, Z7.neg, Z7.zero]; congr 1 <;> congr 1 <;> omega)

private theorem pow_mul_conj_split (u v : Z7) (b1 b2 : Fin 6) :
    mul (match b1.val with
      | 0 => ⟨u, Z7.zero⟩ | 1 => ⟨Z7.zero, u⟩ | 2 => ⟨Z7.neg u, u⟩
      | 3 => ⟨Z7.neg u, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg u⟩ | _ => ⟨u, Z7.neg u⟩)
      (conj (match b2.val with
      | 0 => ⟨v, Z7.zero⟩ | 1 => ⟨Z7.zero, v⟩ | 2 => ⟨Z7.neg v, v⟩
      | 3 => ⟨Z7.neg v, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg v⟩ | _ => ⟨v, Z7.neg v⟩)) =
    let w := Z7.mul u (Z7.conj v)
    match (b1.val + 6 - b2.val) % 6 with
    | 0 => ⟨w, Z7.zero⟩ | 1 => ⟨Z7.zero, w⟩ | 2 => ⟨Z7.neg w, w⟩
    | 3 => ⟨Z7.neg w, Z7.zero⟩ | 4 => ⟨Z7.zero, Z7.neg w⟩ | _ => ⟨w, Z7.neg w⟩ := by
  rcases b1 with ⟨b1, hb1⟩; rcases b2 with ⟨b2, hb2⟩
  have h1 : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 ∨ b1 = 4 ∨ b1 = 5 := by omega
  have h2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 ∨ b2 = 4 ∨ b2 = 5 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul, conj, Z7.conj_zero, Z7.conj_neg, Z7.neg_zero, Z7.neg_neg,
             Z7.add_zero_left, Z7.add_zero_right, Z7.sub_zero_left, Z7.sub_zero_right,
             Z7.mul_zero_left, Z7.mul_zero_right, Z7.mul_neg_left, Z7.mul_neg_right,
             Z7.sub_self_neg, Z7.add_neg_self, Z7.add_neg_left] <;>
  (try rfl) <;>
  (cases (Z7.mul u (Z7.conj v)); simp only [Z7.add, Z7.sub, Z7.neg, Z7.zero]; congr 1 <;> congr 1 <;> omega)

theorem pow_conj_mul_nat (a1 a2 b1 b2 : Nat) :
    mul (conj (pow a1 b1)) (pow a2 b2) =
      pow ((a2 % 7 + 7 - a1 % 7) % 7) ((b2 % 6 + 6 - b1 % 6) % 6) := by
  rw [pow_mod_eq a1 b1, pow_mod_eq a2 b2]
  unfold pow
  simp only [Nat.mod_mod]
  have h := pow_conj_mul_split (Z7.pow (a1 % 7)) (Z7.pow (a2 % 7))
    ⟨b1 % 6, Nat.mod_lt b1 (by decide)⟩ ⟨b2 % 6, Nat.mod_lt b2 (by decide)⟩
  dsimp only at h
  rw [h]
  have h7 := Z7.conj_mul_pow ⟨a1 % 7, Nat.mod_lt a1 (by decide)⟩ ⟨a2 % 7, Nat.mod_lt a2 (by decide)⟩
  dsimp only at h7
  rw [h7]

theorem pow_mul_conj_nat (a1 a2 b1 b2 : Nat) :
    mul (pow a1 b1) (conj (pow a2 b2)) =
      pow ((a1 % 7 + 7 - a2 % 7) % 7) ((b1 % 6 + 6 - b2 % 6) % 6) := by
  rw [pow_mod_eq a1 b1, pow_mod_eq a2 b2]
  unfold pow
  simp only [Nat.mod_mod]
  have h := pow_mul_conj_split (Z7.pow (a1 % 7)) (Z7.pow (a2 % 7))
    ⟨b1 % 6, Nat.mod_lt b1 (by decide)⟩ ⟨b2 % 6, Nat.mod_lt b2 (by decide)⟩
  dsimp only at h
  rw [h]
  have h7 := Z7.mul_conj_pow ⟨a1 % 7, Nat.mod_lt a1 (by decide)⟩ ⟨a2 % 7, Nat.mod_lt a2 (by decide)⟩
  dsimp only at h7
  rw [h7]

theorem mul_zero_left (x : Z42) : mul zero x = zero := by
  cases x; simp only [mul, zero, Z7.mul_zero_left, Z7.sub_zero_right, Z7.add_zero_right]

theorem mul_one_left (x : Z42) : mul one x = x := by
  rcases x with ⟨xa, xb⟩; cases xa; cases xb
  simp only [mul, one, Z7.one, Z7.zero, Z7.mul, Z7.sub, Z7.add]
  congr 1 <;> congr 1 <;> omega

theorem add_zero_left (x : Z42) : add zero x = x := by
  cases x; simp only [add, zero, Z7.add_zero_left]

theorem add_zero_right (x : Z42) : add x zero = x := by
  cases x; simp only [add, zero, Z7.add_zero_right]

theorem conj_zero : conj zero = zero := rfl
theorem conj_one : conj one = one := rfl

theorem pow_normSq (a b : Nat) :
    normSq (pow a b) = one := by
  rw [pow_mod_eq a b]
  have h : ∀ (u : Fin 7) (v : Fin 6), normSq (pow u.val v.val) = one := by decide
  exact h ⟨a % 7, Nat.mod_lt a (by decide)⟩ ⟨b % 6, Nat.mod_lt b (by decide)⟩

theorem ofInt_zero : ofInt 0 = zero := rfl

end Z42

/-- Primitive root powers `3^r mod 7` enumerating `F_7^x = {1, 3, 2, 6, 4, 5}`. -/
def primPow7 (r : Nat) : Nat :=
  match r with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 6
  | 4 => 4
  | _ => 5

/-- All `48` explicit vectors in `Z[zeta_42]^6`:
    - `0..5`: standard orthonormal basis `I_6` (`norm2 = 1`)
    - `6 + 6*t + c` (`t in 0..6`, `c in 0..5`): Gauss-sum Hadamard bases (`norm2 = 6`). -/
def vec48 (i : Fin 48) (r : Fin 6) : Z42 :=
  if i.val < 6 then
    if i.val = r.val then Z42.one else Z42.zero
  else
    let t := (i.val - 6) / 6
    let c := (i.val - 6) % 6
    Z42.pow (t * primPow7 r.val) (r.val * c)

/-- Exact integer squared norm of vector `i`: `1` for standard basis, `6` for Hadamard bases. -/
def norm48Val (i : Fin 48) : Int :=
  if i.val < 6 then 1 else 6

/-- Exact Hermitian inner product `v_i^* v_j = sum_{r=0}^5 conj(v_i[r]) * v_j[r]` in `Z[zeta_42]`. -/
def inner48 (i j : Fin 48) : Z42 :=
  let t0 := Z42.mul (Z42.conj (vec48 i ⟨0, by decide⟩)) (vec48 j ⟨0, by decide⟩)
  let t1 := Z42.mul (Z42.conj (vec48 i ⟨1, by decide⟩)) (vec48 j ⟨1, by decide⟩)
  let t2 := Z42.mul (Z42.conj (vec48 i ⟨2, by decide⟩)) (vec48 j ⟨2, by decide⟩)
  let t3 := Z42.mul (Z42.conj (vec48 i ⟨3, by decide⟩)) (vec48 j ⟨3, by decide⟩)
  let t4 := Z42.mul (Z42.conj (vec48 i ⟨4, by decide⟩)) (vec48 j ⟨4, by decide⟩)
  let t5 := Z42.mul (Z42.conj (vec48 i ⟨5, by decide⟩)) (vec48 j ⟨5, by decide⟩)
  Z42.add (Z42.add (Z42.add (Z42.add (Z42.add t0 t1) t2) t3) t4) t5

/-- Multiplicative-character Gauss sum `G(dt, dc) = sum_{r=0}^5 zeta_7^{dt * 3^r} * zeta_6^{dc * r}`. -/
def gaussSum (dt dc : Nat) : Z42 :=
  let t0 := Z42.pow (dt * 1) (dc * 0)
  let t1 := Z42.pow (dt * 3) (dc * 1)
  let t2 := Z42.pow (dt * 2) (dc * 2)
  let t3 := Z42.pow (dt * 6) (dc * 3)
  let t4 := Z42.pow (dt * 4) (dc * 4)
  let t5 := Z42.pow (dt * 5) (dc * 5)
  Z42.add (Z42.add (Z42.add (Z42.add (Z42.add t0 t1) t2) t3) t4) t5

/-- Exact modulus-squared table for all `42` Gauss sums `(dt, dc) in Fin 7 x Fin 6`. -/
def gaussSumNormInt (dt dc : Nat) : Int :=
  if dt % 7 = 0 then
    if dc % 6 = 0 then 36 else 0
  else
    if dc % 6 = 0 then 1 else 7

theorem gaussSum_exact_spectrum :
    ∀ (dt : Fin 7) (dc : Fin 6),
      Z42.normSq (gaussSum dt.val dc.val) = Z42.ofInt (gaussSumNormInt dt.val dc.val) := by
  decide

private theorem mod7_diff_mul (s t x : Nat) :
    (t * x % 7 + 7 - s * x % 7) % 7 = ((t + 7 - s % 7) % 7 * x) % 7 := by
  have hs : s % 7 < 7 := Nat.mod_lt s (by decide)
  have ht : t % 7 < 7 := Nat.mod_lt t (by decide)
  have hx : x % 7 < 7 := Nat.mod_lt x (by decide)
  have h1 : t * x % 7 = (t % 7) * (x % 7) % 7 := by rw [Nat.mul_mod]
  have h2 : s * x % 7 = (s % 7) * (x % 7) % 7 := by rw [Nat.mul_mod]
  have h3 : ((t + 7 - s % 7) % 7 * x) % 7 = ((t % 7 + 7 - s % 7) % 7 * (x % 7)) % 7 := by
    rw [Nat.mul_mod]
    have h4 : (t + 7 - s % 7) % 7 = (t % 7 + 7 - s % 7) % 7 := by omega
    rw [h4, Nat.mod_mod]
  rw [h1, h2, h3]
  have hfin : ∀ (a b c : Fin 7),
      (b.val * c.val % 7 + 7 - a.val * c.val % 7) % 7 =
        ((b.val + 7 - a.val) % 7 * c.val) % 7 := by decide
  exact hfin ⟨s % 7, hs⟩ ⟨t % 7, ht⟩ ⟨x % 7, hx⟩

private theorem mod6_diff_mul (c1 c2 r : Nat) :
    (r * c2 % 6 + 6 - r * c1 % 6) % 6 = ((c2 + 6 - c1 % 6) % 6 * r) % 6 := by
  have h1 : c1 % 6 < 6 := Nat.mod_lt c1 (by decide)
  have h2 : c2 % 6 < 6 := Nat.mod_lt c2 (by decide)
  have hr : r % 6 < 6 := Nat.mod_lt r (by decide)
  have e1 : r * c2 % 6 = (r % 6) * (c2 % 6) % 6 := by rw [Nat.mul_mod]
  have e2 : r * c1 % 6 = (r % 6) * (c1 % 6) % 6 := by rw [Nat.mul_mod]
  have e3 : ((c2 + 6 - c1 % 6) % 6 * r) % 6 = ((c2 % 6 + 6 - c1 % 6) % 6 * (r % 6)) % 6 := by
    rw [Nat.mul_mod]
    have e4 : (c2 + 6 - c1 % 6) % 6 = (c2 % 6 + 6 - c1 % 6) % 6 := by omega
    rw [e4, Nat.mod_mod]
  rw [e1, e2, e3]
  have hfin : ∀ (a b c : Fin 6),
      (c.val * b.val % 6 + 6 - c.val * a.val % 6) % 6 =
        ((b.val + 6 - a.val) % 6 * c.val) % 6 := by decide
  exact hfin ⟨c1 % 6, h1⟩ ⟨c2 % 6, h2⟩ ⟨r % 6, hr⟩

/-- Exact reduction: inner product of ANY two Hadamard-basis vectors equals a Gauss sum! -/
theorem inner48_hadamard_reduce (i j : Fin 48) (hi : ¬ i.val < 6) (hj : ¬ j.val < 6) :
    inner48 i j =
      gaussSum
        (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7)
        (((j.val - 6) % 6 + 6 - ((i.val - 6) % 6) % 6) % 6) := by
  unfold inner48 gaussSum
  simp only [vec48, hi, hj, ↓reduceIte, primPow7]
  rw [Z42.pow_conj_mul_nat, Z42.pow_conj_mul_nat, Z42.pow_conj_mul_nat,
      Z42.pow_conj_mul_nat, Z42.pow_conj_mul_nat, Z42.pow_conj_mul_nat]
  rw [Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 1),
      Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 3),
      Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 2),
      Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 6),
      Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 4),
      Z42.pow_mod_eq (((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 * 5)]
  rw [mod7_diff_mul, mod7_diff_mul, mod7_diff_mul, mod7_diff_mul, mod7_diff_mul, mod7_diff_mul]
  rw [mod6_diff_mul, mod6_diff_mul, mod6_diff_mul, mod6_diff_mul, mod6_diff_mul, mod6_diff_mul]

private theorem inner48_std_norm :
    ∀ k : Fin 6, inner48 ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ = Z42.ofInt 1 := by
  decide

/-- Exact squared norm of every one of the 48 vectors (`1` or `6`, strictly positive). -/
theorem vec48_exact_norms (i : Fin 48) :
    inner48 i i = Z42.ofInt (norm48Val i) ∧ 0 < norm48Val i := by
  by_cases hi : i.val < 6
  · have hk := inner48_std_norm ⟨i.val, hi⟩
    have heq : (⟨i.val, Nat.lt_trans hi (by decide)⟩ : Fin 48) = i := rfl
    rw [heq] at hk
    refine ⟨?_, ?_⟩
    · simp only [norm48Val, hi, ↓reduceIte]; exact hk
    · simp only [norm48Val, hi, ↓reduceIte]; omega
  · have hred := inner48_hadamard_reduce i i hi hi
    have ht : ((i.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7 = 0 := by omega
    have hc : ((i.val - 6) % 6 + 6 - ((i.val - 6) % 6) % 6) % 6 = 0 := by omega
    rw [ht, hc] at hred
    have hg0 : gaussSum 0 0 = Z42.ofInt 6 := by decide
    refine ⟨?_, ?_⟩
    · simp only [norm48Val, hi, ↓reduceIte]; rw [hred, hg0]
    · simp only [norm48Val, hi, ↓reduceIte]; omega

private theorem inner48_std_std :
    ∀ a b : Fin 6, a.val < b.val →
      Z42.normSq (inner48 ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ ⟨b.val, Nat.lt_trans b.isLt (by decide)⟩) = Z42.ofInt 0 := by
  decide

private theorem vec48_std_val (k r : Fin 6) :
    vec48 ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ r = if k.val = r.val then Z42.one else Z42.zero := by
  have hk : k.val < 6 := k.isLt
  simp only [vec48, hk, ↓reduceIte]

private theorem inner48_std_eq (i : Fin 6) (j : Fin 48) :
    inner48 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ j = vec48 j i := by
  unfold inner48
  rw [vec48_std_val i ⟨0, by decide⟩, vec48_std_val i ⟨1, by decide⟩,
      vec48_std_val i ⟨2, by decide⟩, vec48_std_val i ⟨3, by decide⟩,
      vec48_std_val i ⟨4, by decide⟩, vec48_std_val i ⟨5, by decide⟩]
  rcases i with ⟨iv, hiv⟩
  have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Z42.conj_zero, Z42.conj_one,
               Z42.mul_zero_left, Z42.mul_one_left,
               Z42.add_zero_left, Z42.add_zero_right]

private theorem inner48_std_had (i : Fin 6) (t : Fin 7) (c : Fin 6) :
    Z42.normSq (inner48 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ ⟨6 + 6 * t.val + c.val, by omega⟩) = Z42.ofInt 1 := by
  rw [inner48_std_eq i ⟨6 + 6 * t.val + c.val, by omega⟩]
  have hhi : ¬ (6 + 6 * t.val + c.val < 6) := by omega
  simp only [vec48, hhi, ↓reduceIte]
  exact Z42.pow_normSq _ _

/-- MAIN UNCONDITIONAL THEOREM (Tier 1a):
    Every distinct pair `(i, j)` (`i < j`) among all `48` vectors in `Z[zeta_42]^6` has exact
    integer squared inner product `m in {0, 1, 7}` satisfying `|v_i^* v_j|^2 / (||v_i||^2 ||v_j||^2) <= 7/36`. -/
theorem gauss_sum_6x48_exact_coherence (i j : Fin 48) (hlt : i.val < j.val) :
    ∃ m : Int, Z42.normSq (inner48 i j) = Z42.ofInt m ∧
      36 * m ≤ 7 * (norm48Val i * norm48Val j) := by
  cases Nat.decLt i.val 6 with
  | isTrue hi =>
    cases Nat.decLt j.val 6 with
    | isTrue hj =>
      refine ⟨0, ?_, ?_⟩
      · exact inner48_std_std ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
      · simp only [norm48Val, hi, hj, ↓reduceIte]; omega
    | isFalse hj =>
      refine ⟨1, ?_, ?_⟩
      · have ht : (j.val - 6) / 6 < 7 := by omega
        have hc : (j.val - 6) % 6 < 6 := Nat.mod_lt _ (by decide)
        have hsh := inner48_std_had ⟨i.val, hi⟩ ⟨(j.val - 6) / 6, ht⟩ ⟨(j.val - 6) % 6, hc⟩
        have hjeq : (⟨6 + 6 * ((j.val - 6) / 6) + (j.val - 6) % 6, by omega⟩ : Fin 48) = j := by
          apply Fin.ext; dsimp; omega
        have hieq : (⟨i.val, by omega⟩ : Fin 48) = i := rfl
        rw [hieq, hjeq] at hsh
        exact hsh
      · simp only [norm48Val, hi, hj, ↓reduceIte]; omega
  | isFalse hi =>
    have hj : ¬ j.val < 6 := by omega
    let dt := ((j.val - 6) / 6 + 7 - ((i.val - 6) / 6) % 7) % 7
    let dc := ((j.val - 6) % 6 + 6 - ((i.val - 6) % 6) % 6) % 6
    have hdt : dt < 7 := Nat.mod_lt _ (by decide)
    have hdc : dc < 6 := Nat.mod_lt _ (by decide)
    have hred := inner48_hadamard_reduce i j hi hj
    have hsp := gaussSum_exact_spectrum ⟨dt, hdt⟩ ⟨dc, hdc⟩
    have hdt0_imp : dt % 7 = 0 → dc % 6 ≠ 0 := by
      intro h1 h2
      have hti : (i.val - 6) / 6 < 7 := by omega
      have htj : (j.val - 6) / 6 < 7 := by omega
      have hci : (i.val - 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have hcj : (j.val - 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      omega
    refine ⟨gaussSumNormInt dt dc, ?_, ?_⟩
    · rw [hred]; exact hsp
    · simp only [norm48Val, hi, hj, ↓reduceIte]
      unfold gaussSumNormInt
      cases Nat.decEq (dt % 7) 0 with
      | isTrue h1 =>
        have hdcne : dc % 6 ≠ 0 := hdt0_imp h1
        simp only [h1, ↓reduceIte, hdcne]; omega
      | isFalse h1 =>
        cases Nat.decEq (dc % 6) 0 with
        | isTrue h2 => simp only [h1, ↓reduceIte, h2]; omega
        | isFalse h2 => simp only [h1, ↓reduceIte, h2]; omega

/-- Single-basis frame operator contribution `sum_{k=0}^5 u_{t,k}[r] * conj(u_{t,k}[c])`. -/
def basisFrameOp (t : Nat) (r c : Fin 6) : Z42 :=
  let term (k : Nat) : Z42 :=
    Z42.mul (Z42.pow (t * primPow7 r.val) (r.val * k))
            (Z42.conj (Z42.pow (t * primPow7 c.val) (c.val * k)))
  Z42.add (Z42.add (Z42.add (Z42.add (Z42.add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5)

/-- Exact scaled frame operator `6 * S = 6 * I_6 + sum_{t=0}^6 basisFrameOp t` equals `48 * I_6` (`S = 8 I_6`). -/
def frameOp6x48 (r c : Fin 6) : Z42 :=
  let stdPart := if r = c then Z42.ofInt 6 else Z42.zero
  let sumT : Z42 :=
    Z42.add (Z42.add (Z42.add (Z42.add (Z42.add (Z42.add
      (basisFrameOp 0 r c) (basisFrameOp 1 r c)) (basisFrameOp 2 r c))
      (basisFrameOp 3 r c)) (basisFrameOp 4 r c)) (basisFrameOp 5 r c)) (basisFrameOp 6 r c)
  Z42.add stdPart sumT

private theorem basisFrameOp_reduce (t : Nat) (r c : Fin 6) :
    basisFrameOp t r c =
      let da := ((t * primPow7 r.val) % 7 + 7 - (t * primPow7 c.val) % 7) % 7
      let term (k : Nat) : Z42 := Z42.pow da (((r.val * k) % 6 + 6 - (c.val * k) % 6) % 6)
      Z42.add (Z42.add (Z42.add (Z42.add (Z42.add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5) := by
  unfold basisFrameOp
  simp only [Z42.pow_mul_conj_nat]

private theorem basisFrameOp_diag_fin :
    ∀ r : Fin 6,
      (let term (k : Nat) : Z42 := Z42.pow 0 (((r.val * k) % 6 + 6 - (r.val * k) % 6) % 6)
       Z42.add (Z42.add (Z42.add (Z42.add (Z42.add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5)) =
      Z42.ofInt 6 := by
  decide

private theorem basisFrameOp_offdiag_fin :
    ∀ (da : Fin 7) (r c : Fin 6), r ≠ c →
      (let term (k : Nat) : Z42 := Z42.pow da.val (((r.val * k) % 6 + 6 - (c.val * k) % 6) % 6)
       Z42.add (Z42.add (Z42.add (Z42.add (Z42.add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5)) =
      Z42.zero := by
  decide

theorem basisFrameOp_exact (t : Nat) (r c : Fin 6) :
    basisFrameOp t r c = if r = c then Z42.ofInt 6 else Z42.zero := by
  rw [basisFrameOp_reduce]
  by_cases hrc : r = c
  · subst hrc
    have hda0 : ((t * primPow7 r.val) % 7 + 7 - (t * primPow7 r.val) % 7) % 7 = 0 := by omega
    simp only [hda0, ↓reduceIte]
    exact basisFrameOp_diag_fin r
  · simp only [hrc, ↓reduceIte]
    have hda : ((t * primPow7 r.val) % 7 + 7 - (t * primPow7 c.val) % 7) % 7 < 7 := Nat.mod_lt _ (by decide)
    exact basisFrameOp_offdiag_fin ⟨_, hda⟩ r c hrc

theorem gauss_sum_6x48_is_tight_frame :
    ∀ r c : Fin 6, frameOp6x48 r c = if r = c then Z42.ofInt 48 else Z42.zero := by
  intro r c
  unfold frameOp6x48
  rw [basisFrameOp_exact 0, basisFrameOp_exact 1, basisFrameOp_exact 2,
      basisFrameOp_exact 3, basisFrameOp_exact 4, basisFrameOp_exact 5, basisFrameOp_exact 6]
  by_cases h : r = c
  · simp only [h, ↓reduceIte]; decide
  · simp only [h, ↓reduceIte]; decide

/-- Exact certification that `mu^2 = 7/36` strictly beats ALL SIX live `gnikylime/GameofSloanes`
    (`e43ad02a`) world records `(6, 43)..(6, 48)` (by restriction for `n = 43..47` and full `n = 48`). -/
theorem gauss_sum_6x48_beats_all_six_live_gos_records :
    7 * (100000000 : Int) ^ 2 < 36 * (44190326 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (44643020 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45132430 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45560317 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45924802 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (46253866 : Int) ^ 2 := by
  decide

end Cert_Exact_6x48_Zeta42
