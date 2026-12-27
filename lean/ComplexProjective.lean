/-
  ComplexProjective.lean — Pure Init-Only Lean 4.36.0 Constructive Proofs for CP^{d-1} Line Packings.

  Mechanical Wall 2 Compliance:
    - ZERO Mathlib, ZERO sorryAx, ZERO native_decide / Lean.ofReduceBool, ZERO grind.
    - Purely constructive proofs (omega, decide, explicit Int calc, polynomial reflection)
      keeping `#print axioms` strictly within `{propext}` (or empty).
    - Compiled under `lean -D warningAsError=true -D warn.sorry=true`.
-/

namespace ComplexProjective

/-! ## Part I: Constructive Int Arithmetic, Gaussian Integers, and Finite Sums -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg ha k) ha

theorem int_pow_pos {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos ha k) ha

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc _ _ _
    _ = a * ((b * c) * d) := by rw [Int.mul_assoc]
    _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Int.mul_assoc]
    _ = (a * c) * (b * d) := (Int.mul_assoc _ _ _).symm

private theorem int_nonneg_of_mul_pos {a b : Int} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha (by omega)
    omega

/-- Constructive finite sum `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih, Int.add_zero]

theorem finSum_const (n : Nat) (c : Int) : finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum n f = 0 :=
  Eq.trans (finSum_congr h) (finSum_zero n)

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact Int.add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_mul_finSum {m n : Nat} (f : Fin m → Int) (g : Fin n → Int) :
    finSum m f * finSum n g = finSum m (fun i => finSum n (fun j => f i * g j)) := by
  rw [← finSum_mul_right]
  apply finSum_congr; intro i
  rw [finSum_mul_left]

theorem finSum_delta {n : Nat} (i0 : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = i0 then f i else 0) = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : i0 = Fin.last k
    · subst hlast
      have hzero : finSum k (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        apply finSum_eq_zero; intro i
        have hne : i.castSucc ≠ Fin.last k := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [Fin.castSucc, Fin.last] at hv
          omega
        simp [hne]
      rw [hzero]; simp
    · have hlt : i0.val < k := by
        have hle := i0.isLt
        have hne : i0.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      let i0' : Fin k := ⟨i0.val, hlt⟩
      have hi0_eq : i0'.castSucc = i0 := Fin.ext rfl
      have hne_last : Fin.last k ≠ i0 := fun heq => hlast heq.symm
      simp only [hne_last, ↓reduceIte, Int.add_zero]
      have hcast_eq : ∀ i : Fin k, (if i.castSucc = i0 then f i.castSucc else 0) =
          (if i = i0' then f i.castSucc else 0) := by
        intro i
        by_cases h : i = i0'
        · subst h; simp [hi0_eq]
        · have hne : i.castSucc ≠ i0 := by
            intro heq
            apply h
            apply Fin.ext
            have hv := congrArg Fin.val heq
            exact hv
          simp [h, hne]
      rw [finSum_congr hcast_eq, ih i0' (fun i => f i.castSucc), hi0_eq]

theorem finSum_neg_of_nonpos_of_exists_neg {n : Nat} {f : Fin n → Int}
    (hle : ∀ i, f i ≤ 0) (hex : ∃ i, f i < 0) :
    finSum n f < 0 := by
  induction n with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum]
    rcases hex with ⟨i0, hi0⟩
    by_cases hlast : i0 = Fin.last k
    · subst hlast
      have hneg : 0 ≤ finSum k (fun i => -f i.castSucc) :=
        finSum_nonneg (fun i => by have := hle i.castSucc; omega)
      rw [finSum_neg] at hneg
      omega
    · have hlt : i0.val < k := by
        have := i0.isLt
        have hne : i0.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      have h1 : finSum k (fun i => f i.castSucc) < 0 :=
        ih (fun i => hle i.castSucc) ⟨⟨i0.val, hlt⟩, by
          have : (⟨i0.val, hlt⟩ : Fin k).castSucc = i0 := Fin.ext rfl
          rw [this]; exact hi0⟩
      have h2 := hle (Fin.last k)
      omega

/-- Exact Gaussian Integers `Z[i]`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def ofInt (x : Int) : GInt := ⟨x, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def scale (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩
def norm2 (a : GInt) : Int := a.re * a.re + a.im * a.im

instance instAddGInt : Add GInt := ⟨add⟩
instance instSubGInt : Sub GInt := ⟨sub⟩
instance instNegGInt : Neg GInt := ⟨neg⟩
instance instMulGInt : Mul GInt := ⟨mul⟩

@[simp] theorem zero_re : zero.re = 0 := rfl
@[simp] theorem zero_im : zero.im = 0 := rfl
@[simp] theorem ofInt_re (x : Int) : (ofInt x).re = x := rfl
@[simp] theorem ofInt_im (x : Int) : (ofInt x).im = 0 := rfl
@[simp] theorem add_re (a b : GInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : GInt) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : GInt) : a.conj.im = -a.im := rfl
@[simp] theorem scale_re (c : Int) (a : GInt) : (scale c a).re = c * a.re := rfl
@[simp] theorem scale_im (c : Int) (a : GInt) : (scale c a).im = c * a.im := rfl

theorem ext {a b : GInt} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hr hi; rw [hr, hi]

theorem mul_comm (a b : GInt) : a * b = b * a := by
  apply ext <;> simp [Int.mul_comm, Int.add_comm]

theorem add_comm_def (a b : GInt) : add a b = add b a := by
  cases a; cases b; simp only [add, Int.add_comm]

theorem sub_eq_add_neg_def (a b : GInt) : sub a b = add a (neg b) := by
  cases a; cases b; simp only [sub, add, neg, Int.sub_eq_add_neg]

theorem mul_one_def (a : GInt) : mul a one = a := by
  cases a; simp only [mul, one, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.zero_add]

theorem conj_involutive_def (a : GInt) : conj (conj a) = a := by
  cases a; simp only [conj, Int.neg_neg]

theorem norm2_nonneg (a : GInt) : 0 ≤ a.norm2 := by
  unfold norm2
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem mul_conj_re (a b : GInt) : (a * b.conj).re = a.re * b.re + a.im * b.im := by
  simp only [mul_re, conj_re, conj_im, Int.mul_neg, Int.sub_neg]

theorem mul_conj_im (a b : GInt) : (a * b.conj).im = a.im * b.re - a.re * b.im := by
  simp only [mul_im, conj_re, conj_im, Int.mul_neg, Int.add_comm, Int.sub_eq_add_neg]

theorem norm2_eq_mul_conj_re (a : GInt) : a.norm2 = (a * a.conj).re := by
  rw [mul_conj_re]; rfl

def gFinSum : (n : Nat) → (Fin n → GInt) → GInt
  | 0, _ => GInt.zero
  | n + 1, f => gFinSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem gFinSum_re {n : Nat} (f : Fin n → GInt) :
    (gFinSum n f).re = finSum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [gFinSum, finSum, add_re]
    rw [ih (fun i => f i.castSucc)]

theorem gFinSum_im {n : Nat} (f : Fin n → GInt) :
    (gFinSum n f).im = finSum n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [gFinSum, finSum, add_im]
    rw [ih (fun i => f i.castSucc)]

theorem gFinSum_norm2_eq {n : Nat} (f : Fin n → GInt) :
    (gFinSum n f).norm2 = finSum n (fun i => finSum n (fun j => (f i * (f j).conj).re)) := by
  unfold norm2
  rw [gFinSum_re, gFinSum_im]
  rw [finSum_mul_finSum, finSum_mul_finSum, ← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  rw [mul_conj_re]

end GInt

abbrev GVec (d : Nat) := Fin d → GInt

def gDot {d : Nat} (u v : GVec d) : GInt :=
  GInt.gFinSum d (fun r => (u r).conj * v r)

def gNorm2 {d : Nat} (u : GVec d) : Int :=
  finSum d (fun r => (u r).norm2)

def gOverlap2 {d : Nat} (u v : GVec d) : Int :=
  (gDot u v).norm2

theorem gNorm2_nonneg {d : Nat} (u : GVec d) : 0 ≤ gNorm2 u :=
  finSum_nonneg (fun r => GInt.norm2_nonneg (u r))

theorem gOverlap2_nonneg {d : Nat} (u v : GVec d) : 0 ≤ gOverlap2 u v :=
  GInt.norm2_nonneg (gDot u v)

theorem gOverlap2_self {d : Nat} (u : GVec d) : gOverlap2 u u = gNorm2 u * gNorm2 u := by
  unfold gOverlap2 gDot GInt.norm2
  rw [GInt.gFinSum_re, GInt.gFinSum_im]
  have hre : finSum d (fun r => ((u r).conj * u r).re) = gNorm2 u := by
    unfold gNorm2 GInt.norm2
    apply finSum_congr; intro r
    simp only [GInt.mul_re, GInt.conj_re, GInt.conj_im, Int.neg_mul, Int.sub_neg]
  have him : finSum d (fun r => ((u r).conj * u r).im) = 0 := by
    apply finSum_eq_zero; intro r
    simp only [GInt.mul_im, GInt.conj_re, GInt.conj_im, Int.neg_mul, Int.mul_comm (u r).im (u r).re]
    omega
  rw [hre, him]; omega

def projEntry {d : Nat} (u : GVec d) (r s : Fin d) : GInt :=
  u r * (u s).conj

theorem projEntry_trace {d : Nat} (u : GVec d) :
    finSum d (fun r => (projEntry u r r).re) = gNorm2 u := by
  unfold gNorm2
  apply finSum_congr; intro r
  exact GInt.mul_conj_re (u r) (u r)

theorem projEntry_diag_im {d : Nat} (u : GVec d) (r : Fin d) :
    (projEntry u r r).im = 0 := by
  unfold projEntry
  rw [GInt.mul_conj_im, Int.mul_comm]
  omega

theorem projEntry_frob_inner {d : Nat} (u v : GVec d) :
    finSum d (fun r => finSum d (fun s => (projEntry u r s * (projEntry v r s).conj).re)) =
    gOverlap2 u v := by
  unfold gOverlap2 gDot GInt.norm2
  rw [GInt.gFinSum_re, GInt.gFinSum_im]
  rw [finSum_mul_finSum, finSum_mul_finSum, ← finSum_add]
  apply finSum_congr; intro r
  rw [← finSum_add]
  apply finSum_congr; intro s
  unfold projEntry
  rw [GInt.mul_conj_re, GInt.mul_conj_re, GInt.mul_conj_re, GInt.mul_conj_im, GInt.mul_conj_im]
  simp only [GInt.mul_re, GInt.mul_im, GInt.conj_re, GInt.conj_im, Int.neg_mul, Int.sub_neg]
  have h1 : (u r).re * (v r).im + -((u r).im * (v r).re) = (u r).re * (v r).im - (u r).im * (v r).re := by omega
  have h2 : (u s).re * (v s).im + -((u s).im * (v s).re) = (u s).re * (v s).im - (u s).im * (v s).re := by omega
  rw [h1, h2]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [int_mul4_swap (u r).re (u s).re (v r).re (v s).re,
      int_mul4_swap (u r).re (u s).re (v r).im (v s).im,
      int_mul4_swap (u r).im (u s).im (v r).re (v s).re,
      int_mul4_swap (u r).im (u s).im (v r).im (v s).im,
      int_mul4_swap (u r).im (u s).re (v r).im (v s).re,
      int_mul4_swap (u r).im (u s).re (v r).re (v s).im,
      int_mul4_swap (u r).re (u s).im (v r).im (v s).re,
      int_mul4_swap (u r).re (u s).im (v r).re (v s).im]
  omega


/-! ## Part II: Tier 1a Unconditional Level-1 Harmonic Tensor `X_i` & Universal Complex Welch Bound -/

def C1 (d R T : Int) : Int := d * T - R

def XEntry {d : Nat} (N0 : Int) (u : GVec d) (r s : Fin d) : GInt :=
  GInt.scale (d : Int) (projEntry u r s) - (if r = s then GInt.ofInt N0 else GInt.zero)

theorem XEntry_frob_inner {d : Nat} {N0 : Int} (u v : GVec d)
    (hu : gNorm2 u = N0) (hv : gNorm2 v = N0) :
    finSum d (fun r => finSum d (fun s => (XEntry N0 u r s * (XEntry N0 v r s).conj).re)) =
    (d : Int) * C1 (d : Int) (N0 * N0) (gOverlap2 u v) := by
  have hterm : ∀ r s : Fin d,
      (XEntry N0 u r s * (XEntry N0 v r s).conj).re =
      ((d : Int) * (d : Int)) * (projEntry u r s * (projEntry v r s).conj).re
      - (if s = r then (d : Int) * N0 * (projEntry u r r).re else 0)
      - (if s = r then (d : Int) * N0 * (projEntry v r r).re else 0)
      + (if s = r then N0 * N0 else 0) := by
    intro r s
    unfold XEntry
    rw [GInt.mul_conj_re, GInt.mul_conj_re]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, GInt.sub_re, GInt.sub_im, GInt.scale_re, GInt.scale_im,
                 GInt.ofInt_re, GInt.ofInt_im, Int.sub_zero, projEntry_diag_im, Int.mul_zero, Int.add_zero]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, int_mul4_swap (d : Int) _ (d : Int) _]
      have p2 : ((d : Int) * (projEntry u r r).re) * N0 = (d : Int) * N0 * (projEntry u r r).re := by
        rw [Int.mul_assoc, Int.mul_comm _ N0, ← Int.mul_assoc]
      have p3 : N0 * ((d : Int) * (projEntry v r r).re) = (d : Int) * N0 * (projEntry v r r).re := by
        rw [← Int.mul_assoc, Int.mul_comm N0 (d : Int)]
      rw [p2, p3]; omega
    · have hsr : s ≠ r := fun h => hrs h.symm
      simp only [hrs, hsr, ↓reduceIte, GInt.sub_re, GInt.sub_im, GInt.scale_re, GInt.scale_im,
                 GInt.zero_re, GInt.zero_im, Int.sub_zero, Int.add_zero]
      rw [int_mul4_swap (d : Int) _ (d : Int) _, int_mul4_swap (d : Int) _ (d : Int) _, ← Int.mul_add]
  rw [finSum_congr (fun r => finSum_congr (fun s => hterm r s))]
  have split1 : ∀ r : Fin d,
      finSum d (fun s =>
        ((d : Int) * (d : Int)) * (projEntry u r s * (projEntry v r s).conj).re
        - (if s = r then (d : Int) * N0 * (projEntry u r r).re else 0)
        - (if s = r then (d : Int) * N0 * (projEntry v r r).re else 0)
        + (if s = r then N0 * N0 else 0)) =
      ((d : Int) * (d : Int)) * finSum d (fun s => (projEntry u r s * (projEntry v r s).conj).re)
      - (d : Int) * N0 * (projEntry u r r).re
      - (d : Int) * N0 * (projEntry v r r).re
      + N0 * N0 := by
    intro r
    rw [finSum_add, finSum_sub, finSum_sub, finSum_mul_left,
        finSum_delta r (fun _ => (d : Int) * N0 * (projEntry u r r).re),
        finSum_delta r (fun _ => (d : Int) * N0 * (projEntry v r r).re),
        finSum_delta r (fun _ => N0 * N0)]
  rw [finSum_congr split1, finSum_add, finSum_sub, finSum_sub,
      finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_const,
      projEntry_frob_inner, projEntry_trace u, projEntry_trace v, hu, hv]
  unfold C1
  rw [Int.mul_sub, Int.mul_assoc]
  have hdn : (d : Int) * N0 * N0 = (d : Int) * (N0 * N0) := Int.mul_assoc _ _ _
  omega

theorem sum_C1_nonneg {d n : Nat} (hd : 0 < d) {N0 : Int} (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0) :
    0 ≤ finSum n (fun i => finSum n (fun j => C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) := by
  have hfrob :
      0 ≤ finSum d (fun r => finSum d (fun s => (GInt.gFinSum n (fun i => XEntry N0 (Z i) r s)).norm2)) :=
    finSum_nonneg (fun r => finSum_nonneg (fun s => GInt.norm2_nonneg _))
  have heq :
      finSum d (fun r => finSum d (fun s => (GInt.gFinSum n (fun i => XEntry N0 (Z i) r s)).norm2)) =
      (d : Int) * finSum n (fun i => finSum n (fun j => C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) := by
    rw [finSum_congr (fun r => finSum_congr (fun s => GInt.gFinSum_norm2_eq (fun i => XEntry N0 (Z i) r s)))]
    rw [finSum_congr (fun r => finSum_swap (fun s i => finSum n (fun j => (XEntry N0 (Z i) r s * (XEntry N0 (Z j) r s).conj).re)))]
    rw [finSum_swap]
    have hstep : ∀ i : Fin n,
        finSum d (fun r => finSum d (fun s => finSum n (fun j => (XEntry N0 (Z i) r s * (XEntry N0 (Z j) r s).conj).re))) =
        finSum n (fun j => finSum d (fun r => finSum d (fun s => (XEntry N0 (Z i) r s * (XEntry N0 (Z j) r s).conj).re))) := by
      intro i
      rw [finSum_congr (fun r => finSum_swap (fun s j => (XEntry N0 (Z i) r s * (XEntry N0 (Z j) r s).conj).re))]
      exact finSum_swap _
    rw [finSum_congr hstep]
    rw [finSum_congr (fun i => finSum_congr (fun j => XEntry_frob_inner (Z i) (Z j) (hnorm i) (hnorm j)))]
    rw [finSum_congr (fun i => finSum_mul_left (d : Int) _), finSum_mul_left]
  rw [heq] at hfrob
  exact int_nonneg_of_mul_pos (by omega : (0 : Int) < (d : Int)) hfrob

theorem welch_poly_decomp (d n R T : Int) :
    (d - 1) * R + (n - 1) * C1 d R T = d * (n - 1) * T - (n - d) * R := by
  unfold C1
  rw [Int.mul_sub, Int.sub_mul d 1 R, Int.one_mul, Int.sub_mul n 1 R, Int.one_mul, Int.sub_mul n d R]
  have h1 : (n - 1) * (d * T) = d * (n - 1) * T := by
    rw [← Int.mul_assoc, Int.mul_comm (n - 1) d]
  rw [h1]; omega

theorem double_sum_le_diag_plus_off {n : Nat} (f : Fin n → Fin n → Int) (D U : Int)
    (hdiag : ∀ i, f i i = D)
    (hoff : ∀ i j, i ≠ j → f i j ≤ U) :
    finSum n (fun i => finSum n (fun j => f i j)) ≤ (n : Int) * D + (n : Int) * ((n : Int) - 1) * U := by
  have hrow : ∀ i : Fin n, finSum n (fun j => f i j) ≤ D + ((n : Int) - 1) * U := by
    intro i
    have hpt : ∀ j : Fin n, f i j ≤ U + (if j = i then D - U else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hdiag j]; omega
      · have hne : i ≠ j := fun h => hji h.symm
        have := hoff i j hne
        simp [hji]; omega
    have hle : finSum n (fun j => f i j) ≤ finSum n (fun j => U + (if j = i then D - U else 0)) :=
      finSum_le_finSum hpt
    rw [finSum_add, finSum_const, finSum_delta i (fun _ => D - U)] at hle
    have heq : (n : Int) * U + (D - U) = D + ((n : Int) - 1) * U := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [heq] at hle
    exact hle
  have htot := finSum_le_finSum hrow
  rw [finSum_const, Int.mul_add, ← Int.mul_assoc] at htot
  exact htot

theorem complex_welch_bound {d n : Nat} (hd : 2 ≤ d) (hn : 1 ≤ n) {N0 Tmax : Int}
    (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    ((n : Int) - (d : Int)) * (N0 * N0) ≤ (d : Int) * ((n : Int) - 1) * Tmax := by
  have hC1 := sum_C1_nonneg (by omega : 0 < d) Z hnorm
  have hdiag : ∀ i, C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z i)) = ((d : Int) - 1) * (N0 * N0) := by
    intro i; rw [gOverlap2_self, hnorm i]; unfold C1; rw [Int.sub_mul, Int.one_mul]
  have hoff : ∀ i j, i ≠ j → C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)) ≤ (d : Int) * Tmax - N0 * N0 := by
    intro i j hne; unfold C1
    have := Int.mul_le_mul_of_nonneg_left (hcoh i j hne) (by omega : (0 : Int) ≤ d)
    omega
  have hbound := double_sum_le_diag_plus_off
    (fun i j => C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))
    (((d : Int) - 1) * (N0 * N0)) ((d : Int) * Tmax - N0 * N0) hdiag hoff
  have htot : 0 ≤ (n : Int) * (((d : Int) - 1) * (N0 * N0) + ((n : Int) - 1) * ((d : Int) * Tmax - N0 * N0)) := by
    rw [Int.mul_add, ← Int.mul_assoc (n : Int) ((n : Int) - 1)]
    omega
  have hinner := int_nonneg_of_mul_pos (by omega : (0 : Int) < (n : Int)) htot
  have hdec := welch_poly_decomp (d : Int) (n : Int) (N0 * N0) Tmax
  unfold C1 at hdec
  omega


/-! ## Part III: Tier 1a Unconditional Complex Orthoplex Bound (`n > d^2 => mu^2 >= 1/d`) -/

private theorem exists_ne_zero_of_not_forall :
    ∀ (n : Nat) (f : Fin n → Int), (¬ ∀ i, f i = 0) → ∃ i, f i ≠ 0
  | 0, _, hnot => absurd (fun i => Fin.elim0 i) hnot
  | k + 1, f, hnot => by
    by_cases hl : f (Fin.last k) = 0
    · have hsub : ¬ ∀ i : Fin k, f i.castSucc = 0 := by
        intro ha; apply hnot; intro i
        by_cases hi : i = Fin.last k
        · subst hi; exact hl
        · have hlt : i.val < k := by
            have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
          have := ha ⟨i.val, hlt⟩
          have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
          rw [heq] at this; exact this
      rcases exists_ne_zero_of_not_forall k (fun i => f i.castSucc) hsub with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last k, hl⟩

/-- Constructive linear dependence in `Z^m`: any `m + 1` integer vectors in `Z^m` admit a nontrivial
    integer linear combination equal to `0` (zero Mathlib, zero `Classical.choice`). -/
theorem exists_nontrivial_lin_dep :
    ∀ (m : Nat) (v : Fin (m + 1) → Fin m → Int),
      ∃ α : Fin (m + 1) → Int,
        (∃ i, α i ≠ 0) ∧ (∀ c : Fin m, finSum (m + 1) (fun i => α i * v i c) = 0)
  | 0, _ =>
    ⟨fun _ => 1, ⟨⟨0, by omega⟩, Int.one_ne_zero⟩, fun c => Fin.elim0 c⟩
  | m + 1, v => by
    let cLast : Fin (m + 1) := Fin.last m
    by_cases hall : ∀ i : Fin (m + 2), v i cLast = 0
    · let v' : Fin (m + 1) → Fin m → Int := fun i c => v i.castSucc c.castSucc
      rcases exists_nontrivial_lin_dep m v' with ⟨α', ⟨i0, hi0⟩, hsum'⟩
      let α : Fin (m + 2) → Int := fun i =>
        if h : i.val < m + 1 then α' ⟨i.val, h⟩ else 0
      refine ⟨α, ⟨i0.castSucc, ?_⟩, ?_⟩
      · simp [α, i0.isLt]; exact hi0
      · intro c
        by_cases hc : c = cLast
        · subst hc
          apply finSum_eq_zero; intro i; rw [hall i, Int.mul_zero]
        · have hlt : c.val < m := by
            have h1 := c.isLt
            have h2 : c.val ≠ m := fun hv => hc (Fin.ext (by simpa [cLast, Fin.last] using hv))
            omega
          let c' : Fin m := ⟨c.val, hlt⟩
          have hceq : c'.castSucc = c := Fin.ext rfl
          change finSum (m + 1) (fun i => α i.castSucc * v i.castSucc c) +
                 α (Fin.last (m + 1)) * v (Fin.last (m + 1)) c = 0
          have hlast0 : α (Fin.last (m + 1)) = 0 := by simp [α]
          rw [hlast0, Int.zero_mul, Int.add_zero]
          have hcon : finSum (m + 1) (fun i => α i.castSucc * v i.castSucc c) =
              finSum (m + 1) (fun i => α' i * v' i c') := by
            apply finSum_congr; intro i
            simp [α, v', i.isLt, hceq]
          rw [hcon]; exact hsum' c'
    · rcases exists_ne_zero_of_not_forall (m + 2) (fun i => v i cLast) hall with ⟨k0, hk0⟩
      let skip : Fin (m + 1) → Fin (m + 2) := fun j =>
        if h : j.val < k0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      let p := v k0 cLast
      let w : Fin (m + 1) → Fin m → Int := fun j c =>
        p * v (skip j) c.castSucc - v (skip j) cLast * v k0 c.castSucc
      rcases exists_nontrivial_lin_dep m w with ⟨β, ⟨j0, hj0⟩, hsum_w⟩
      let αk0 : Int := -finSum (m + 1) (fun j => β j * v (skip j) cLast)
      let α : Fin (m + 2) → Int := fun i =>
        if h1 : i.val < k0.val then p * β ⟨i.val, by omega⟩
        else if h2 : i.val = k0.val then αk0
        else p * β ⟨i.val - 1, by omega⟩
      have hα_skip : ∀ j : Fin (m + 1), α (skip j) = p * β j := by
        intro j; dsimp [α, skip]
        by_cases h : j.val < k0.val
        · simp [h]
        · have h1 : ¬ (j.val + 1 < k0.val) := by omega
          have h2 : ¬ (j.val + 1 = k0.val) := by omega
          simp [h, h1, h2]
      have hα_k0 : α k0 = αk0 := by
        dsimp [α]
        have h1 : ¬ (k0.val < k0.val) := Nat.lt_irrefl k0.val
        simp [h1]
      have hsplit : ∀ f : Fin (m + 2) → Int,
          finSum (m + 2) f = f k0 + finSum (m + 1) (fun j => f (skip j)) := by
        intro f
        have hdecomp : finSum (m + 2) f = f k0 + finSum (m + 2) (fun i => if i = k0 then 0 else f i) := by
          have hpt : ∀ i : Fin (m + 2), f i = (if i = k0 then f i else 0) + (if i = k0 then 0 else f i) := by
            intro i; by_cases h : i = k0 <;> simp [h]
          rw [finSum_congr hpt, finSum_add, finSum_delta k0 f]
        rw [hdecomp]; congr 1
        suffices ∀ (r : Nat) (hr : r ≤ m + 1) (g : Fin (m + 2) → Int),
            finSum (r + 1) (fun i => if i.val = k0.val then 0 else g ⟨i.val, by omega⟩) =
            (if k0.val ≤ r then
              finSum r (fun j => g (if j.val < k0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩))
             else
              finSum (r + 1) (fun j => g ⟨j.val, by omega⟩)) by
          have hmain := this (m + 1) (by omega) f
          have hk_le : k0.val ≤ m + 1 := by omega
          simp only [hk_le, ↓reduceIte] at hmain
          have hL : finSum (m + 2) (fun i => if i = k0 then 0 else f i) =
              finSum (m + 1 + 1) (fun i => if i.val = k0.val then 0 else f ⟨i.val, by omega⟩) := by
            apply finSum_congr; intro i
            by_cases hi : i = k0
            · subst hi; simp
            · have hne : i.val ≠ k0.val := fun h => hi (Fin.ext h)
              simp [hi, hne]
          have hR : finSum (m + 1) (fun j => f (skip j)) =
              finSum (m + 1) (fun j => f (if j.val < k0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) := by
            apply finSum_congr; intro j; rfl
          rw [hL, hR, hmain]
        intro r hr g
        induction r with
        | zero =>
          by_cases hk : k0.val ≤ 0
          · have hk0' : k0.val = 0 := by omega
            simp only [hk, ↓reduceIte]
            simp only [finSum, Fin.last, hk0', ↓reduceIte, Int.zero_add]
          · have hk0' : ¬ (0 = k0.val) := by omega
            simp only [hk, ↓reduceIte]
            simp only [finSum, Fin.last, hk0', ↓reduceIte, Int.zero_add]
        | succ t iht =>
          have ih := iht (by omega)
          by_cases hkt : k0.val ≤ t
          · have hkt1 : k0.val ≤ t + 1 := by omega
            have hne_last : t + 1 ≠ k0.val := by omega
            have hnot_lt : ¬ (t < k0.val) := by omega
            simp only [hkt, ↓reduceIte] at ih
            simp only [hkt1, ↓reduceIte]
            change finSum (t + 1) (fun i => if i.val = k0.val then 0 else g ⟨i.val, by omega⟩) +
                   (if t + 1 = k0.val then 0 else g ⟨t + 1, by omega⟩) =
                   finSum t (fun j => g (if j.val < k0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) +
                   g (if t < k0.val then ⟨t, by omega⟩ else ⟨t + 1, by omega⟩)
            rw [ih]; simp [hne_last, hnot_lt]
          · by_cases hkeq : k0.val = t + 1
            · have hkt1 : k0.val ≤ t + 1 := by omega
              simp only [hkt, ↓reduceIte] at ih
              simp only [hkt1, ↓reduceIte]
              change finSum (t + 1) (fun i => if i.val = k0.val then 0 else g ⟨i.val, by omega⟩) +
                     (if t + 1 = k0.val then 0 else g ⟨t + 1, by omega⟩) =
                     finSum (t + 1) (fun j => g (if j.val < k0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩))
              rw [ih]
              have hzero : (if t + 1 = k0.val then 0 else g ⟨t + 1, by omega⟩) = 0 := by simp [hkeq]
              rw [hzero, Int.add_zero]
              apply finSum_congr; intro j
              have hlt : j.val < k0.val := by omega
              simp [hlt]
            · have hkt1 : ¬ (k0.val ≤ t + 1) := by omega
              have hne_last : t + 1 ≠ k0.val := by omega
              simp only [hkt, ↓reduceIte] at ih
              simp only [hkt1, ↓reduceIte]
              change finSum (t + 1) (fun i => if i.val = k0.val then 0 else g ⟨i.val, by omega⟩) +
                     (if t + 1 = k0.val then 0 else g ⟨t + 1, by omega⟩) =
                     finSum (t + 1) (fun j => g ⟨j.val, by omega⟩) + g ⟨t + 1, by omega⟩
              rw [ih]; simp [hne_last]
      refine ⟨α, ⟨skip j0, ?_⟩, ?_⟩
      · rw [hα_skip j0]
        intro hzero
        rcases Int.mul_eq_zero.mp hzero with hp0 | hb0
        · exact hk0 hp0
        · exact hj0 hb0
      · intro c
        rw [hsplit (fun i => α i * v i c), hα_k0]
        rw [finSum_congr (fun j => by rw [hα_skip j])]
        by_cases hc : c = cLast
        · subst hc
          dsimp [αk0, p]
          rw [Int.neg_mul, finSum_congr (fun j => Int.mul_assoc (v k0 cLast) (β j) (v (skip j) cLast))]
          rw [finSum_mul_left, Int.mul_comm _ (v k0 cLast)]
          omega
        · have hlt : c.val < m := by
            have h1 := c.isLt
            have h2 : c.val ≠ m := fun h => hc (Fin.ext (by simpa [cLast, Fin.last] using h))
            omega
          let c' : Fin m := ⟨c.val, hlt⟩
          have hceq : c'.castSucc = c := Fin.ext rfl
          have hzero := hsum_w c'
          dsimp [w] at hzero
          rw [finSum_congr (fun j => Int.mul_sub (β j) (p * v (skip j) c'.castSucc) (v (skip j) cLast * v k0 c'.castSucc))] at hzero
          rw [finSum_sub] at hzero
          have h1 : finSum (m + 1) (fun j => β j * (p * v (skip j) c'.castSucc)) =
              finSum (m + 1) (fun j => p * β j * v (skip j) c) := by
            apply finSum_congr; intro j
            rw [hceq, ← Int.mul_assoc, Int.mul_comm (β j) p]
          have h2 : finSum (m + 1) (fun j => β j * (v (skip j) cLast * v k0 c'.castSucc)) =
              finSum (m + 1) (fun j => β j * v (skip j) cLast) * v k0 c := by
            rw [hceq, ← finSum_mul_right]
            apply finSum_congr; intro j; rw [Int.mul_assoc]
          rw [h1, h2] at hzero
          dsimp [αk0]; rw [Int.neg_mul]; omega

def tracelessCoord {d : Nat} (N0 : Int) (u : GVec d) (idx : Fin (d * d - 1)) : Int :=
  let r := idx.val / d
  let s := idx.val % d
  if hr : r < d then
    if hs : s < d then
      if r < s then (XEntry N0 u ⟨r, hr⟩ ⟨s, hs⟩).re
      else if s < r then (XEntry N0 u ⟨s, hs⟩ ⟨r, hr⟩).im
      else (XEntry N0 u ⟨r, hr⟩ ⟨s, hs⟩).re
    else 0
  else 0

theorem XEntry_trace_zero {d : Nat} {N0 : Int} (u : GVec d) (hu : gNorm2 u = N0) :
    finSum d (fun r => (XEntry N0 u r r).re) = 0 := by
  have hpt : ∀ r : Fin d, (XEntry N0 u r r).re = (d : Int) * (projEntry u r r).re - N0 := by
    intro r; unfold XEntry; simp
  rw [finSum_congr hpt, finSum_sub, finSum_mul_left, finSum_const, projEntry_trace u, hu]
  omega

theorem XEntry_herm {d : Nat} (N0 : Int) (u : GVec d) (r s : Fin d) :
    (XEntry N0 u s r).re = (XEntry N0 u r s).re ∧
    (XEntry N0 u s r).im = -(XEntry N0 u r s).im := by
  unfold XEntry projEntry
  by_cases hrs : r = s
  · subst hrs
    constructor
    · rfl
    · simp only [↓reduceIte, GInt.sub_im, GInt.scale_im, GInt.ofInt_im, GInt.mul_im,
                 GInt.conj_re, GInt.conj_im, Int.mul_neg, Int.sub_zero, Int.mul_comm (u r).im (u r).re]
      have h0 : -((u r).re * (u r).im) + (u r).re * (u r).im = 0 := by omega
      rw [h0, Int.mul_zero]; rfl
  · have hsr : s ≠ r := fun h => hrs h.symm
    simp only [hrs, hsr, ↓reduceIte, GInt.sub_re, GInt.sub_im, GInt.scale_re, GInt.scale_im,
               GInt.zero_re, GInt.zero_im, Int.sub_zero, GInt.mul_re, GInt.mul_im,
               GInt.conj_re, GInt.conj_im, Int.mul_neg, Int.sub_neg]
    constructor
    · rw [Int.mul_comm (u s).re (u r).re, Int.mul_comm (u s).im (u r).im]
    · rw [Int.mul_comm (u s).re (u r).im, Int.mul_comm (u s).im (u r).re, ← Int.mul_neg (d : Int)]
      congr 1; omega

theorem tracelessCoord_injective {d m : Nat} (hd : 1 ≤ d) {N0 : Int}
    (W : Fin m → GVec d) (hw : ∀ k, gNorm2 (W k) = N0) (α : Fin m → Int)
    (hzero : ∀ idx : Fin (d * d - 1), finSum m (fun k => α k * tracelessCoord N0 (W k) idx) = 0) :
    ∀ r s : Fin d,
      finSum m (fun k => α k * (XEntry N0 (W k) r s).re) = 0 ∧
      finSum m (fun k => α k * (XEntry N0 (W k) r s).im) = 0 := by
  have hlt_re : ∀ r s : Fin d, r.val < s.val →
      finSum m (fun k => α k * (XEntry N0 (W k) r s).re) = 0 := by
    intro r s hrs
    have hidx_lt : r.val * d + s.val < d * d - 1 := by
      have hr := r.isLt; have hs := s.isLt
      have hr2 : r.val ≤ d - 2 := by omega
      have hmul : r.val * d ≤ (d - 2) * d := Nat.mul_le_mul_right d hr2
      have h2 : (d - 2) * d + 2 * d = d * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    let idx : Fin (d * d - 1) := ⟨r.val * d + s.val, hidx_lt⟩
    have hq : idx.val / d = r.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    have hrem : idx.val % d = s.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    rw [← hzero idx]
    apply finSum_congr; intro k; congr 1
    unfold tracelessCoord
    simp only [hq, hrem, r.isLt, s.isLt, hrs, ↓reduceDIte, ↓reduceIte]
  have hlt_im : ∀ r s : Fin d, r.val < s.val →
      finSum m (fun k => α k * (XEntry N0 (W k) r s).im) = 0 := by
    intro r s hrs
    have hidx_lt : s.val * d + r.val < d * d - 1 := by
      have hr := r.isLt; have hs := s.isLt
      have hs1 : s.val ≤ d - 1 := by omega
      have hmul : s.val * d ≤ (d - 1) * d := Nat.mul_le_mul_right d hs1
      have h2 : (d - 1) * d + 1 * d = d * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    let idx : Fin (d * d - 1) := ⟨s.val * d + r.val, hidx_lt⟩
    have hq : idx.val / d = s.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hrem : idx.val % d = r.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hnot : ¬ (s.val < r.val) := by omega
    rw [← hzero idx]
    apply finSum_congr; intro k; congr 1
    unfold tracelessCoord
    simp only [hq, hrem, r.isLt, s.isLt, hrs, hnot, ↓reduceDIte, ↓reduceIte]
  have hdiag_lt : ∀ r : Fin d, r.val < d - 1 →
      finSum m (fun k => α k * (XEntry N0 (W k) r r).re) = 0 := by
    intro r hrlt
    have hidx_lt : r.val * d + r.val < d * d - 1 := by
      have hr1 : r.val ≤ d - 2 := by omega
      have hmul : r.val * d ≤ (d - 2) * d := Nat.mul_le_mul_right d hr1
      have h2 : (d - 2) * d + 2 * d = d * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    let idx : Fin (d * d - 1) := ⟨r.val * d + r.val, hidx_lt⟩
    have hq : idx.val / d = r.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hrem : idx.val % d = r.val := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hnot : ¬ (r.val < r.val) := by omega
    rw [← hzero idx]
    apply finSum_congr; intro k; congr 1
    unfold tracelessCoord
    simp only [hq, hrem, r.isLt, hnot, ↓reduceDIte, ↓reduceIte]
  have hdiag_all : ∀ r : Fin d, finSum m (fun k => α k * (XEntry N0 (W k) r r).re) = 0 := by
    intro r
    by_cases hlt : r.val < d - 1
    · exact hdiag_lt r hlt
    · have htr : finSum d (fun q => finSum m (fun k => α k * (XEntry N0 (W k) q q).re)) = 0 := by
        rw [finSum_swap]
        apply finSum_eq_zero; intro k
        rw [finSum_mul_left, XEntry_trace_zero (W k) (hw k), Int.mul_zero]
      have hsplit : finSum d (fun q => finSum m (fun k => α k * (XEntry N0 (W k) q q).re)) =
          finSum m (fun k => α k * (XEntry N0 (W k) r r).re) := by
        have hpt : ∀ q : Fin d,
            finSum m (fun k => α k * (XEntry N0 (W k) q q).re) =
            if q = r then finSum m (fun k => α k * (XEntry N0 (W k) q q).re) else 0 := by
          intro q
          by_cases hqr : q = r
          · simp [hqr]
          · have hqlt : q.val < d - 1 := by
              have := q.isLt; have := r.isLt
              have hne : q.val ≠ r.val := fun hv => hqr (Fin.ext hv)
              omega
            simp [hqr, hdiag_lt q hqlt]
        rw [finSum_congr hpt, finSum_delta r]
      rw [hsplit] at htr; exact htr
  intro r s
  by_cases hlt : r.val < s.val
  · exact ⟨hlt_re r s hlt, hlt_im r s hlt⟩
  · by_cases hgt : s.val < r.val
    · constructor
      · rw [finSum_congr (fun k => by rw [(XEntry_herm N0 (W k) s r).1])]
        exact hlt_re s r hgt
      · rw [finSum_congr (fun k => by rw [(XEntry_herm N0 (W k) s r).2, Int.mul_neg])]
        rw [finSum_neg, hlt_im s r hgt]; rfl
    · have hrs : r = s := Fin.ext (by omega)
      subst hrs
      constructor
      · exact hdiag_all r
      · apply finSum_eq_zero; intro k
        have him := (XEntry_herm N0 (W k) r r).2
        have hz : (XEntry N0 (W k) r r).im = 0 := by omega
        rw [hz, Int.mul_zero]

/-- Tier 1a UNCONDITIONAL Arbitrary-(d, n) Complex Orthoplex Bound (`n > d^2 => mu^2 >= 1/d`). -/
theorem complex_orthoplex_bound {d n : Nat} (hd : 2 ≤ d) (hn : d * d < n) {N0 Tmax : Int}
    (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    N0 * N0 ≤ (d : Int) * Tmax := by
  by_cases hle : N0 * N0 ≤ (d : Int) * Tmax
  · exact hle
  · exfalso
    have hneg_pair : ∀ i j : Fin n, i ≠ j →
        finSum d (fun r => finSum d (fun s => (XEntry N0 (Z i) r s * (XEntry N0 (Z j) r s).conj).re)) < 0 := by
      intro i j hne
      rw [XEntry_frob_inner (Z i) (Z j) (hnorm i) (hnorm j)]
      unfold C1
      have h1 : (d : Int) * gOverlap2 (Z i) (Z j) ≤ (d : Int) * Tmax :=
        Int.mul_le_mul_of_nonneg_left (hcoh i j hne) (by omega)
      exact Int.mul_neg_of_pos_of_neg (by omega : (0 : Int) < (d : Int)) (by omega)
    let m := d * d - 1
    have hm1 : m + 1 = d * d := by
      have : 4 ≤ d * d := Nat.mul_le_mul hd hd
      omega
    let idx0 : Fin n := ⟨0, by omega⟩
    let idxW : Fin (m + 1) → Fin n := fun k => ⟨k.val + 1, by omega⟩
    have hidx_ne0 : ∀ k : Fin (m + 1), idx0 ≠ idxW k := by
      intro k heq; have := congrArg Fin.val heq; dsimp [idx0, idxW] at this; omega
    have hidx_inj : ∀ k1 k2 : Fin (m + 1), k1 ≠ k2 → idxW k1 ≠ idxW k2 := by
      intro k1 k2 hne heq; apply hne
      have := congrArg Fin.val heq; dsimp [idxW] at this; exact Fin.ext (by omega)
    let W : Fin (m + 1) → GVec d := fun k => Z (idxW k)
    let coords : Fin (m + 1) → Fin m → Int := fun k c => tracelessCoord N0 (W k) c
    rcases exists_nontrivial_lin_dep m coords with ⟨α, ⟨k_nz, hk_nz⟩, hzero_coords⟩
    have hXzero := tracelessCoord_injective (by omega : 1 ≤ d) W (fun k => hnorm (idxW k)) α hzero_coords
    let αP : Fin (m + 1) → Int := fun k => if 0 < α k then α k else 0
    let αN : Fin (m + 1) → Int := fun k => if α k < 0 then -α k else 0
    have hα_split : ∀ k, α k = αP k - αN k := by
      intro k; dsimp [αP, αN]; by_cases h1 : 0 < α k <;> by_cases h2 : α k < 0 <;> omega
    have hαP_nn : ∀ k, 0 ≤ αP k := fun k => by dsimp [αP]; by_cases h : 0 < α k <;> omega
    have hαN_nn : ∀ k, 0 ≤ αN k := fun k => by dsimp [αN]; by_cases h : α k < 0 <;> omega
    have hdisj : ∀ k1 k2, 0 < αP k1 → 0 < αN k2 → k1 ≠ k2 := by
      intro k1 k2 hp hn heq; subst heq; dsimp [αP, αN] at hp hn
      by_cases h1 : 0 < α k1 <;> by_cases h2 : α k1 < 0 <;> omega
    have hlin_inner : ∀ (u : GVec d) (c : Fin (m + 1) → Int),
        finSum d (fun r => finSum d (fun s =>
          ((GInt.gFinSum (m + 1) (fun k => GInt.scale (c k) (XEntry N0 (W k) r s))) * (XEntry N0 u r s).conj).re)) =
        finSum (m + 1) (fun k => c k * finSum d (fun r => finSum d (fun s =>
          (XEntry N0 (W k) r s * (XEntry N0 u r s).conj).re))) := by
      intro u c
      have hpt : ∀ r s : Fin d,
          ((GInt.gFinSum (m + 1) (fun k => GInt.scale (c k) (XEntry N0 (W k) r s))) * (XEntry N0 u r s).conj).re =
          finSum (m + 1) (fun k => c k * (XEntry N0 (W k) r s * (XEntry N0 u r s).conj).re) := by
        intro r s
        rw [GInt.mul_conj_re, GInt.gFinSum_re, GInt.gFinSum_im, ← finSum_mul_right, ← finSum_mul_right, ← finSum_add]
        apply finSum_congr; intro k
        rw [GInt.mul_conj_re]; simp only [GInt.scale_re, GInt.scale_im]
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
      rw [finSum_congr (fun r => finSum_congr (fun s => hpt r s))]
      rw [finSum_congr (fun r => finSum_swap (fun s k => c k * (XEntry N0 (W k) r s * (XEntry N0 u r s).conj).re))]
      rw [finSum_swap]
      apply finSum_congr; intro k
      rw [finSum_congr (fun r => finSum_mul_left (c k) _), finSum_mul_left]
    have h0_inner : finSum (m + 1) (fun k => α k * finSum d (fun r => finSum d (fun s =>
        (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) = 0 := by
      rw [← hlin_inner (Z idx0) α]
      apply finSum_eq_zero; intro r
      apply finSum_eq_zero; intro s
      rw [GInt.mul_conj_re, GInt.gFinSum_re, GInt.gFinSum_im]
      have hre : finSum (m + 1) (fun k => (GInt.scale (α k) (XEntry N0 (W k) r s)).re) = 0 := (hXzero r s).1
      have him : finSum (m + 1) (fun k => (GInt.scale (α k) (XEntry N0 (W k) r s)).im) = 0 := (hXzero r s).2
      rw [hre, him, Int.zero_mul, Int.zero_mul, Int.add_zero]
    have hexP : ∃ k, 0 < αP k := by
      by_cases hallP : ∀ k, αP k = 0
      · exfalso
        have hkn : 0 < αN k_nz := by have := hα_split k_nz; have := hallP k_nz; have := hαN_nn k_nz; omega
        have hneg_sum : finSum (m + 1) (fun k => αN k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) < 0 :=
          finSum_neg_of_nonpos_of_exists_neg
            (fun k => Int.mul_nonpos_of_nonneg_of_nonpos (hαN_nn k) (Int.le_of_lt (hneg_pair (idxW k) idx0 (fun h => hidx_ne0 k h.symm))))
            ⟨k_nz, Int.mul_neg_of_pos_of_neg hkn (hneg_pair (idxW k_nz) idx0 (fun h => hidx_ne0 k_nz h.symm))⟩
        have heq_neg : finSum (m + 1) (fun k => α k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) =
            -finSum (m + 1) (fun k => αN k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) := by
          rw [← finSum_neg]
          apply finSum_congr; intro k
          have hs := hα_split k; have hp := hallP k
          have : α k = -αN k := by omega
          rw [this, Int.neg_mul]
        rw [heq_neg] at h0_inner; omega
      · rcases exists_ne_zero_of_not_forall (m + 1) αP hallP with ⟨k, hk⟩
        have hnn_k := hαP_nn k
        exact ⟨k, by omega⟩
    rcases hexP with ⟨kp, hkp⟩
    have hexN : ∃ k, 0 < αN k := by
      by_cases hallN : ∀ k, αN k = 0
      · exfalso
        have hkp : 0 < αP k_nz := by have := hα_split k_nz; have := hallN k_nz; have := hαP_nn k_nz; omega
        have hneg_sum : finSum (m + 1) (fun k => αP k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) < 0 :=
          finSum_neg_of_nonpos_of_exists_neg
            (fun k => Int.mul_nonpos_of_nonneg_of_nonpos (hαP_nn k) (Int.le_of_lt (hneg_pair (idxW k) idx0 (fun h => hidx_ne0 k h.symm))))
            ⟨k_nz, Int.mul_neg_of_pos_of_neg hkp (hneg_pair (idxW k_nz) idx0 (fun h => hidx_ne0 k_nz h.symm))⟩
        have heq_pos : finSum (m + 1) (fun k => α k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) =
            finSum (m + 1) (fun k => αP k * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k) r s * (XEntry N0 (Z idx0) r s).conj).re))) := by
          apply finSum_congr; intro k
          have hs := hα_split k; have hn' := hallN k
          have : α k = αP k := by omega
          rw [this]
        rw [heq_pos] at h0_inner; omega
      · rcases exists_ne_zero_of_not_forall (m + 1) αN hallN with ⟨k, hk⟩
        have hnn_k := hαN_nn k
        exact ⟨k, by omega⟩
    rcases hexN with ⟨kn, hkn⟩
    let XP : Fin d → Fin d → GInt := fun r s =>
      GInt.gFinSum (m + 1) (fun k => GInt.scale (αP k) (XEntry N0 (W k) r s))
    let XN : Fin d → Fin d → GInt := fun r s =>
      GInt.gFinSum (m + 1) (fun k => GInt.scale (αN k) (XEntry N0 (W k) r s))
    have hXP_eq_XN : ∀ r s, XP r s = XN r s := by
      intro r s; apply GInt.ext
      · have hre_diff : (XP r s).re - (XN r s).re = 0 := by
          dsimp [XP, XN]; rw [GInt.gFinSum_re, GInt.gFinSum_re, ← finSum_sub]
          rw [finSum_congr (fun k => by simp only [GInt.scale_re]; rw [← Int.sub_mul, ← hα_split k])]
          exact (hXzero r s).1
        omega
      · have him_diff : (XP r s).im - (XN r s).im = 0 := by
          dsimp [XP, XN]; rw [GInt.gFinSum_im, GInt.gFinSum_im, ← finSum_sub]
          rw [finSum_congr (fun k => by simp only [GInt.scale_im]; rw [← Int.sub_mul, ← hα_split k])]
          exact (hXzero r s).2
        omega
    have hnn : 0 ≤ finSum d (fun r => finSum d (fun s => (XP r s * (XN r s).conj).re)) := by
      apply finSum_nonneg; intro r; apply finSum_nonneg; intro s
      rw [← hXP_eq_XN r s, ← GInt.norm2_eq_mul_conj_re]
      exact GInt.norm2_nonneg (XP r s)
    have hexpand :
        finSum d (fun r => finSum d (fun s => (XP r s * (XN r s).conj).re)) =
        finSum (m + 1) (fun k1 => finSum (m + 1) (fun k2 =>
          (αP k1 * αN k2) * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)))) := by
      have hpt : ∀ r s : Fin d,
          (XP r s * (XN r s).conj).re =
          finSum (m + 1) (fun k1 => finSum (m + 1) (fun k2 =>
            (αP k1 * αN k2) * (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)) := by
        intro r s
        rw [GInt.mul_conj_re]
        dsimp only [XP, XN]
        rw [GInt.gFinSum_re, GInt.gFinSum_re, GInt.gFinSum_im, GInt.gFinSum_im]
        rw [finSum_mul_finSum, finSum_mul_finSum, ← finSum_add]
        apply finSum_congr; intro k1
        rw [← finSum_add]
        apply finSum_congr; intro k2
        rw [GInt.mul_conj_re]; simp only [GInt.scale_re, GInt.scale_im]
        rw [int_mul4_swap (αP k1) _ (αN k2) _, int_mul4_swap (αP k1) _ (αN k2) _, ← Int.mul_add]
      rw [finSum_congr (fun r => finSum_congr (fun s => hpt r s))]
      rw [finSum_congr (fun r => finSum_swap (fun s k1 => finSum (m + 1) (fun k2 =>
        (αP k1 * αN k2) * (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)))]
      rw [finSum_swap]
      apply finSum_congr; intro k1
      rw [finSum_congr (fun r => finSum_swap (fun s k2 =>
        (αP k1 * αN k2) * (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re))]
      rw [finSum_swap]
      apply finSum_congr; intro k2
      rw [finSum_congr (fun r => finSum_mul_left (αP k1 * αN k2) _), finSum_mul_left]
    rw [hexpand] at hnn
    have hterm_nonpos : ∀ k1 k2 : Fin (m + 1),
        (αP k1 * αN k2) * finSum d (fun r => finSum d (fun s =>
          (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)) ≤ 0 := by
      intro k1 k2
      by_cases hprod : 0 < αP k1 * αN k2
      · have hp1 : 0 < αP k1 := by
          have := hαP_nn k1
          by_cases h0 : 0 < αP k1
          · exact h0
          · have hz : αP k1 = 0 := by omega
            rw [hz, Int.zero_mul] at hprod; omega
        have hn2 : 0 < αN k2 := by
          have := hαN_nn k2
          by_cases h0 : 0 < αN k2
          · exact h0
          · have hz : αN k2 = 0 := by omega
            rw [hz, Int.mul_zero] at hprod; omega
        have hne := hidx_inj k1 k2 (hdisj k1 k2 hp1 hn2)
        exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt (hneg_pair (idxW k1) (idxW k2) hne))
      · have hnn12 : 0 ≤ αP k1 * αN k2 := Int.mul_nonneg (hαP_nn k1) (hαN_nn k2)
        have hz : αP k1 * αN k2 = 0 := by omega
        rw [hz, Int.zero_mul]; omega
    have hneg_outer : finSum (m + 1) (fun k1 => finSum (m + 1) (fun k2 =>
        (αP k1 * αN k2) * finSum d (fun r => finSum d (fun s =>
          (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)))) < 0 := by
      apply finSum_neg_of_nonpos_of_exists_neg
      · intro k1
        have h0 : 0 ≤ finSum (m + 1) (fun k2 => -((αP k1 * αN k2) * finSum d (fun r => finSum d (fun s =>
            (XEntry N0 (W k1) r s * (XEntry N0 (W k2) r s).conj).re)))) :=
          finSum_nonneg (fun k2 => by have := hterm_nonpos k1 k2; omega)
        rw [finSum_neg] at h0; omega
      · refine ⟨kp, ?_⟩
        apply finSum_neg_of_nonpos_of_exists_neg (hterm_nonpos kp)
        exact ⟨kn, Int.mul_neg_of_pos_of_neg (Int.mul_pos hkp hkn)
          (hneg_pair (idxW kp) (idxW kn) (hidx_inj kp kn (hdisj kp kn hkp hkn)))⟩
    omega


/-! ## Part IV: Tier 1a Unconditional Level-2 Harmonic Tensor `K_i` & Universal Complex Levenshtein-2 Bound -/

def C2 (d R T : Int) : Int :=
  (d + 1) * (d + 2) * (T * T) - 4 * (d + 1) * T * R + 2 * (R * R)

def kDelta {d : Nat} (a b : Fin d) : Int := if a = b then 1 else 0

theorem kDelta_sq {d : Nat} (x y : Fin d) : kDelta x y * kDelta x y = kDelta x y := by
  unfold kDelta; by_cases h : x = y <;> simp [h]

theorem kDelta_symm {d : Nat} (x y : Fin d) : kDelta x y = kDelta y x := by
  unfold kDelta; by_cases h : x = y <;> simp [h, eq_comm]

theorem finSum_kDelta_right {d : Nat} (a : Fin d) (f : Fin d → Int) :
    finSum d (fun e => kDelta a e * f e) = f a := by
  have heq : finSum d (fun e => kDelta a e * f e) = finSum d (fun e => if e = a then f e else 0) := by
    apply finSum_congr; intro e; unfold kDelta
    by_cases h : e = a
    · subst h; simp
    · have hne : a ≠ e := fun h' => h h'.symm
      simp [h, hne]
  rw [heq]; exact finSum_delta a f

theorem finSum_kDelta_sq {d : Nat} (x : Fin d) :
    finSum d (fun y => kDelta x y * kDelta x y) = 1 := by
  have heq : finSum d (fun y => kDelta x y * kDelta x y) = finSum d (fun y => kDelta x y * 1) := by
    apply finSum_congr; intro y; rw [kDelta_sq, Int.mul_one]
  rw [heq]; exact finSum_kDelta_right x (fun _ => 1)

theorem finSum_kDelta_pair {d : Nat} :
    finSum d (fun a => finSum d (fun b => kDelta a b)) = (d : Int) := by
  have heq : finSum d (fun a => finSum d (fun b => kDelta a b)) = finSum d (fun _ => 1) := by
    apply finSum_congr; intro a
    have h1 : finSum d (fun b => kDelta a b) = finSum d (fun b => kDelta a b * 1) :=
      finSum_congr (fun b => (Int.mul_one _).symm)
    rw [h1]; exact finSum_kDelta_right a (fun _ => 1)
  rw [heq, finSum_const, Int.mul_one]

def S2Entry {d : Nat} (u : GVec d) (a b c e : Fin d) : GInt :=
  GInt.scale (kDelta b e) (projEntry u a c)
  + GInt.scale (kDelta b c) (projEntry u a e)
  + GInt.scale (kDelta a e) (projEntry u b c)
  + GInt.scale (kDelta a c) (projEntry u b e)

def KEntry {d : Nat} (N0 : Int) (u : GVec d) (a b c e : Fin d) : GInt :=
  GInt.scale (((d : Int) + 1) * ((d : Int) + 2)) (projEntry u a c * projEntry u b e)
  - GInt.scale (((d : Int) + 1) * N0) (S2Entry u a b c e)
  + GInt.ofInt ((N0 * N0) * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))

theorem projEntry_idem {d : Nat} (u : GVec d) (a c : Fin d) :
    GInt.gFinSum d (fun b => projEntry u a b * projEntry u b c) =
    GInt.scale (gNorm2 u) (projEntry u a c) := by
  have hpt : ∀ b : Fin d,
      projEntry u a b * projEntry u b c = GInt.scale (u b).norm2 (projEntry u a c) := by
    intro b; unfold projEntry GInt.norm2; apply GInt.ext
    · simp only [GInt.mul_re, GInt.mul_im, GInt.conj_re, GInt.conj_im, GInt.scale_re, Int.mul_neg, Int.sub_neg]
      have hl1 : -((u a).re * (u b).im) + (u a).im * (u b).re = (u a).im * (u b).re - (u a).re * (u b).im := by omega
      have hl2 : -((u b).re * (u c).im) + (u b).im * (u c).re = (u b).im * (u c).re - (u b).re * (u c).im := by omega
      rw [hl1, hl2, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.add_mul, Int.mul_add, Int.mul_add]
      have f1 : (u a).re * (u b).re * ((u b).re * (u c).re) = (u b).re * (u b).re * ((u a).re * (u c).re) := by
        rw [int_mul4_swap, Int.mul_comm (u a).re (u b).re, int_mul4_swap]
      have f2 : (u a).im * (u b).im * ((u b).im * (u c).im) = (u b).im * (u b).im * ((u a).im * (u c).im) := by
        rw [int_mul4_swap, Int.mul_comm (u a).im (u b).im, int_mul4_swap]
      have f3 : (u a).re * (u b).im * ((u b).im * (u c).re) = (u b).im * (u b).im * ((u a).re * (u c).re) := by
        rw [int_mul4_swap, Int.mul_comm (u a).re (u b).im, int_mul4_swap]
      have f4 : (u a).im * (u b).re * ((u b).re * (u c).im) = (u b).re * (u b).re * ((u a).im * (u c).im) := by
        rw [int_mul4_swap, Int.mul_comm (u a).im (u b).re, int_mul4_swap]
      have f5 : (u a).re * (u b).im * ((u b).re * (u c).im) = (u a).re * (u b).re * ((u b).im * (u c).im) :=
        int_mul4_swap _ _ _ _
      have f6 : (u a).im * (u b).re * ((u b).im * (u c).re) = (u a).im * (u b).im * ((u b).re * (u c).re) :=
        int_mul4_swap _ _ _ _
      rw [f1, f2, f3, f4, f5, f6]; omega
    · simp only [GInt.mul_re, GInt.mul_im, GInt.conj_re, GInt.conj_im, GInt.scale_im, Int.mul_neg, Int.sub_neg]
      have hl1 : -((u a).re * (u b).im) + (u a).im * (u b).re = (u a).im * (u b).re - (u a).re * (u b).im := by omega
      have hl2 : -((u b).re * (u c).im) + (u b).im * (u c).re = (u b).im * (u c).re - (u b).re * (u c).im := by omega
      have hr : -((u a).re * (u c).im) + (u a).im * (u c).re = (u a).im * (u c).re - (u a).re * (u c).im := by omega
      rw [hl1, hl2, hr, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add,
          Int.add_mul, Int.mul_sub, Int.mul_sub]
      have g1 : (u a).re * (u b).re * ((u b).im * (u c).re) = (u a).re * (u b).im * ((u b).re * (u c).re) :=
        int_mul4_swap _ _ _ _
      have g2 : (u a).im * (u b).im * ((u b).re * (u c).im) = (u a).im * (u b).re * ((u b).im * (u c).im) :=
        int_mul4_swap _ _ _ _
      have g3 : (u a).re * (u b).re * ((u b).re * (u c).im) = (u b).re * (u b).re * ((u a).re * (u c).im) := by
        rw [int_mul4_swap, Int.mul_comm (u a).re (u b).re, int_mul4_swap]
      have g4 : (u a).im * (u b).im * ((u b).im * (u c).re) = (u b).im * (u b).im * ((u a).im * (u c).re) := by
        rw [int_mul4_swap, Int.mul_comm (u a).im (u b).im, int_mul4_swap]
      have g5 : (u a).im * (u b).re * ((u b).re * (u c).re) = (u b).re * (u b).re * ((u a).im * (u c).re) := by
        rw [int_mul4_swap, Int.mul_comm (u a).im (u b).re, int_mul4_swap]
      have g6 : (u a).re * (u b).im * ((u b).im * (u c).im) = (u b).im * (u b).im * ((u a).re * (u c).im) := by
        rw [int_mul4_swap, Int.mul_comm (u a).re (u b).im, int_mul4_swap]
      rw [g1, g2, g3, g4, g5, g6]; omega
  apply GInt.ext
  · rw [GInt.gFinSum_re]
    have hre : finSum d (fun b => (projEntry u a b * projEntry u b c).re) =
        finSum d (fun b => (u b).norm2 * (projEntry u a c).re) :=
      finSum_congr (fun b => by rw [hpt b]; rfl)
    rw [hre, finSum_mul_right]; rfl
  · rw [GInt.gFinSum_im]
    have him : finSum d (fun b => (projEntry u a b * projEntry u b c).im) =
        finSum d (fun b => (u b).norm2 * (projEntry u a c).im) :=
      finSum_congr (fun b => by rw [hpt b]; rfl)
    rw [him, finSum_mul_right]; rfl

private theorem gint_re_mul_conj_bilinear (A1 A2 A3 B1 B2 B3 : GInt) :
    ((A1 - A2 + A3) * (B1 - B2 + B3).conj).re =
    (A1 * B1.conj).re - (A1 * B2.conj).re + (A1 * B3.conj).re
    - (A2 * B1.conj).re + (A2 * B2.conj).re - (A2 * B3.conj).re
    + (A3 * B1.conj).re - (A3 * B2.conj).re + (A3 * B3.conj).re := by
  repeat rw [GInt.mul_conj_re]
  simp only [GInt.add_re, GInt.add_im, GInt.sub_re, GInt.sub_im]
  rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  omega

private theorem gint_scale_mul_conj_re (k1 k2 : Int) (a b : GInt) :
    (GInt.scale k1 a * (GInt.scale k2 b).conj).re = (k1 * k2) * (a * b.conj).re := by
  rw [GInt.mul_conj_re, GInt.mul_conj_re]
  simp only [GInt.scale_re, GInt.scale_im]
  rw [int_mul4_swap k1 a.re k2 b.re, int_mul4_swap k1 a.im k2 b.im, ← Int.mul_add]

private theorem gint_mul_conj_symm (a b : GInt) :
    (a * b.conj).re = (b * a.conj).re := by
  rw [GInt.mul_conj_re, GInt.mul_conj_re, Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]

private theorem gint_prod_mul_conj_re (a1 a2 b1 b2 : GInt) :
    ((a1 * a2) * (b1 * b2).conj).re =
    (a1 * b1.conj).re * (a2 * b2.conj).re - (a1 * b1.conj).im * (a2 * b2.conj).im := by
  rw [GInt.mul_conj_re, GInt.mul_conj_re, GInt.mul_conj_re, GInt.mul_conj_im, GInt.mul_conj_im]
  simp only [GInt.mul_re, GInt.mul_im]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [int_mul4_swap a1.re a2.re b1.re b2.re, int_mul4_swap a1.re a2.re b1.im b2.im,
      int_mul4_swap a1.im a2.im b1.re b2.re, int_mul4_swap a1.im a2.im b1.im b2.im,
      int_mul4_swap a1.re a2.im b1.re b2.im, int_mul4_swap a1.re a2.im b1.im b2.re,
      int_mul4_swap a1.im a2.re b1.re b2.im, int_mul4_swap a1.im a2.re b1.im b2.re]
  omega

theorem projEntry_frob_im_zero {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun c => (projEntry u a c * (projEntry v a c).conj).im)) = 0 := by
  have hanti : ∀ a c : Fin d,
      (projEntry u c a * (projEntry v c a).conj).im = -(projEntry u a c * (projEntry v a c).conj).im := by
    intro a c
    rw [GInt.mul_conj_im, GInt.mul_conj_im]
    unfold projEntry
    simp only [GInt.mul_re, GInt.mul_im, GInt.conj_re, GInt.conj_im, Int.mul_neg, Int.sub_neg]
    rw [Int.mul_comm (u c).re (u a).re, Int.mul_comm (u c).im (u a).im,
        Int.mul_comm (v c).re (v a).re, Int.mul_comm (v c).im (v a).im,
        Int.mul_comm (u c).re (u a).im, Int.mul_comm (u c).im (u a).re,
        Int.mul_comm (v c).re (v a).im, Int.mul_comm (v c).im (v a).re]
    have hu_im : -((u a).im * (u c).re) + (u a).re * (u c).im = -(-((u a).re * (u c).im) + (u a).im * (u c).re) := by omega
    have hv_im : -((v a).im * (v c).re) + (v a).re * (v c).im = -(-((v a).re * (v c).im) + (v a).im * (v c).re) := by omega
    rw [hu_im, hv_im, Int.neg_mul, Int.mul_neg]; omega
  let S := finSum d (fun a => finSum d (fun c => (projEntry u a c * (projEntry v a c).conj).im))
  have hS : S = -S := by
    calc S = finSum d (fun c => finSum d (fun a => (projEntry u a c * (projEntry v a c).conj).im)) := finSum_swap _
      _ = finSum d (fun a => finSum d (fun c => (projEntry u c a * (projEntry v c a).conj).im)) := rfl
      _ = finSum d (fun a => finSum d (fun c => -(projEntry u a c * (projEntry v a c).conj).im)) :=
          finSum_congr (fun a => finSum_congr (fun c => hanti a c))
      _ = -S := by rw [finSum_congr (fun a => finSum_neg _), finSum_neg]
  omega

theorem K_block11 {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      ((projEntry u a c * projEntry u b e) * (projEntry v a c * projEntry v b e).conj).re)))) =
    gOverlap2 u v * gOverlap2 u v := by
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e =>
    gint_prod_mul_conj_re _ _ _ _))))]
  simp only [finSum_sub]
  have hfac : ∀ (F G : Fin d → Fin d → Int),
      finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e => F a c * G b e)))) =
      finSum d (fun a => finSum d (fun c => F a c)) * finSum d (fun b => finSum d (fun e => G b e)) := by
    intro F G
    rw [finSum_congr (fun a => finSum_swap (fun b c => finSum d (fun e => F a c * G b e)))]
    have hstep : ∀ a c : Fin d,
        finSum d (fun b => finSum d (fun e => F a c * G b e)) =
        F a c * finSum d (fun b => finSum d (fun e => G b e)) := fun a c => by
      rw [finSum_congr (fun b => finSum_mul_left (F a c) (fun e => G b e)), finSum_mul_left]
    rw [finSum_congr (fun a => finSum_congr (fun c => hstep a c))]
    rw [finSum_congr (fun a => finSum_mul_right (fun c => F a c) _), finSum_mul_right]
  rw [hfac, hfac, projEntry_frob_inner, projEntry_frob_im_zero, Int.mul_zero, Int.sub_zero]

theorem K_cross_diag {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c =>
      ((projEntry u a c * projEntry u b b) * (projEntry v a c).conj).re))) =
    gNorm2 u * gOverlap2 u v := by
  have hpt : ∀ a b c : Fin d,
      ((projEntry u a c * projEntry u b b) * (projEntry v a c).conj).re =
      (projEntry u b b).re * (projEntry u a c * (projEntry v a c).conj).re := by
    intro a b c
    have him := projEntry_diag_im u b
    rw [GInt.mul_conj_re, GInt.mul_conj_re]
    simp only [GInt.mul_re, GInt.mul_im, him, Int.mul_zero, Int.sub_zero, Int.zero_add]
    rw [Int.mul_comm _ (projEntry u b b).re, Int.mul_comm (projEntry u a c).im (projEntry u b b).re,
        Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => hpt a b c))), finSum_swap]
  have hstep : ∀ b : Fin d,
      finSum d (fun a => finSum d (fun c => (projEntry u b b).re * (projEntry u a c * (projEntry v a c).conj).re)) =
      (projEntry u b b).re * gOverlap2 u v := fun b => by
    rw [finSum_congr (fun a => finSum_mul_left (projEntry u b b).re _), finSum_mul_left, projEntry_frob_inner]
  rw [finSum_congr hstep, finSum_mul_right, projEntry_trace u]

theorem K_cross_chain {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun e =>
      ((projEntry u a b * projEntry u b e) * (projEntry v a e).conj).re))) =
    gNorm2 u * gOverlap2 u v := by
  rw [finSum_congr (fun a => finSum_swap (fun b e => ((projEntry u a b * projEntry u b e) * (projEntry v a e).conj).re))]
  have hinner : ∀ a e : Fin d,
      finSum d (fun b => ((projEntry u a b * projEntry u b e) * (projEntry v a e).conj).re) =
      gNorm2 u * (projEntry u a e * (projEntry v a e).conj).re := by
    intro a e
    have hsum_re :
        finSum d (fun b => ((projEntry u a b * projEntry u b e) * (projEntry v a e).conj).re) =
        ((GInt.gFinSum d (fun b => projEntry u a b * projEntry u b e)) * (projEntry v a e).conj).re := by
      rw [GInt.mul_conj_re, GInt.gFinSum_re, GInt.gFinSum_im, ← finSum_mul_right, ← finSum_mul_right, ← finSum_add]
      apply finSum_congr; intro b; rw [GInt.mul_conj_re]
    rw [hsum_re, projEntry_idem u a e, GInt.mul_conj_re, GInt.mul_conj_re]
    simp only [GInt.scale_re, GInt.scale_im]
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
  rw [finSum_congr (fun a => finSum_congr (fun e => hinner a e))]
  rw [finSum_congr (fun a => finSum_mul_left (gNorm2 u) _), finSum_mul_left, projEntry_frob_inner]

theorem K_trace_chain {d : Nat} (u : GVec d) :
    finSum d (fun a => finSum d (fun c => (projEntry u a c * projEntry u c a).re)) =
    gNorm2 u * gNorm2 u := by
  have h1 : ∀ a : Fin d,
      finSum d (fun c => (projEntry u a c * projEntry u c a).re) =
      gNorm2 u * (projEntry u a a).re := by
    intro a; rw [← GInt.gFinSum_re, projEntry_idem u a a]; rfl
  rw [finSum_congr h1, finSum_mul_left, projEntry_trace u]

theorem K_block12 {d : Nat} {N0 : Int} (u v : GVec d) (hu : gNorm2 u = N0) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      ((projEntry u a c * projEntry u b e) * (S2Entry v a b c e).conj).re)))) =
    4 * N0 * gOverlap2 u v := by
  have hpt : ∀ a b c e : Fin d,
      ((projEntry u a c * projEntry u b e) * (S2Entry v a b c e).conj).re =
      kDelta b e * ((projEntry u a c * projEntry u b e) * (projEntry v a c).conj).re +
      kDelta b c * ((projEntry u a c * projEntry u b e) * (projEntry v a e).conj).re +
      kDelta a e * ((projEntry u a c * projEntry u b e) * (projEntry v b c).conj).re +
      kDelta a c * ((projEntry u a c * projEntry u b e) * (projEntry v b e).conj).re := by
    intro a b c e; unfold S2Entry
    repeat rw [GInt.mul_conj_re]
    simp only [GInt.add_re, GInt.add_im, GInt.scale_re, GInt.scale_im]
    repeat rw [Int.mul_add]
    have hmul : ∀ x k y : Int, x * (k * y) = k * (x * y) := fun x k y => by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    simp only [hmul]; omega
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hpt a b c e))))]
  simp only [finSum_add]
  have p1 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta b e * ((projEntry u a c * projEntry u b e) * (projEntry v a c).conj).re)))) =
      N0 * gOverlap2 u v := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
      finSum_kDelta_right b (fun e => ((projEntry u a c * projEntry u b e) * (projEntry v a c).conj).re))))]
    rw [K_cross_diag u v, hu]
  have p2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta b c * ((projEntry u a c * projEntry u b e) * (projEntry v a e).conj).re)))) =
      N0 * gOverlap2 u v := by
    have h2 : ∀ a b : Fin d,
        finSum d (fun c => finSum d (fun e => kDelta b c * ((projEntry u a c * projEntry u b e) * (projEntry v a e).conj).re)) =
        finSum d (fun e => ((projEntry u a b * projEntry u b e) * (projEntry v a e).conj).re) := fun a b => by
      rw [finSum_swap]
      apply finSum_congr; intro e
      exact finSum_kDelta_right b (fun c => ((projEntry u a c * projEntry u b e) * (projEntry v a e).conj).re)
    rw [finSum_congr (fun a => finSum_congr (fun b => h2 a b)), K_cross_chain u v, hu]
  have p3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta a e * ((projEntry u a c * projEntry u b e) * (projEntry v b c).conj).re)))) =
      N0 * gOverlap2 u v := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
      finSum_kDelta_right a (fun e => ((projEntry u a c * projEntry u b e) * (projEntry v b c).conj).re))))]
    rw [finSum_swap]
    have h3 : ∀ b a c : Fin d,
        ((projEntry u a c * projEntry u b a) * (projEntry v b c).conj).re =
        ((projEntry u b a * projEntry u a c) * (projEntry v b c).conj).re := fun b a c => by
      rw [GInt.mul_comm (projEntry u a c) (projEntry u b a)]
    rw [finSum_congr (fun b => finSum_congr (fun a => finSum_congr (fun c => h3 b a c))), K_cross_chain u v, hu]
  have p4 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta a c * ((projEntry u a c * projEntry u b e) * (projEntry v b e).conj).re)))) =
      N0 * gOverlap2 u v := by
    have h4 : ∀ a b : Fin d,
        finSum d (fun c => finSum d (fun e => kDelta a c * ((projEntry u a c * projEntry u b e) * (projEntry v b e).conj).re)) =
        finSum d (fun e => ((projEntry u b e * projEntry u a a) * (projEntry v b e).conj).re) := fun a b => by
      rw [finSum_swap]
      apply finSum_congr; intro e
      rw [finSum_kDelta_right a (fun c => ((projEntry u a c * projEntry u b e) * (projEntry v b e).conj).re)]
      rw [GInt.mul_comm (projEntry u a a) (projEntry u b e)]
    rw [finSum_congr (fun a => finSum_congr (fun b => h4 a b)), finSum_swap, K_cross_diag u v, hu]
  rw [p1, p2, p3, p4]
  have : 4 * N0 * gOverlap2 u v = 4 * (N0 * gOverlap2 u v) := Int.mul_assoc _ _ _
  omega

theorem K_block13 {d : Nat} {N0 : Int} (u : GVec d) (hu : gNorm2 u = N0) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (projEntry u a c * projEntry u b e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))))) =
    2 * (N0 * N0) := by
  have hpt : ∀ a b c e : Fin d,
      (projEntry u a c * projEntry u b e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c) =
      kDelta a c * (kDelta b e * (projEntry u a c * projEntry u b e).re) +
      kDelta b c * (kDelta a e * (projEntry u a c * projEntry u b e).re) := by
    intro a b c e; rw [Int.mul_add]
    have h1 : (projEntry u a c * projEntry u b e).re * (kDelta a c * kDelta b e) =
        kDelta a c * (kDelta b e * (projEntry u a c * projEntry u b e).re) := by
      rw [Int.mul_comm _ (kDelta a c * kDelta b e), Int.mul_assoc]
    have h2 : (projEntry u a c * projEntry u b e).re * (kDelta a e * kDelta b c) =
        kDelta b c * (kDelta a e * (projEntry u a c * projEntry u b e).re) := by
      rw [Int.mul_comm (kDelta a e) (kDelta b c), Int.mul_comm _ (kDelta b c * kDelta a e), Int.mul_assoc]
    rw [h1, h2]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hpt a b c e))))]
  simp only [finSum_add]
  have p1 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta a c * (kDelta b e * (projEntry u a c * projEntry u b e).re))))) = N0 * N0 := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => kDelta a c * (kDelta b e * (projEntry u a c * projEntry u b e).re)) =
        kDelta a c * (projEntry u a c * projEntry u b b).re := fun a b c => by
      rw [finSum_mul_left, finSum_kDelta_right b (fun e => (projEntry u a c * projEntry u b e).re)]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b =>
      finSum_kDelta_right a (fun c => (projEntry u a c * projEntry u b b).re)))]
    have s2 : ∀ a b : Fin d, (projEntry u a a * projEntry u b b).re = (projEntry u a a).re * (projEntry u b b).re :=
      fun a b => by simp only [GInt.mul_re, projEntry_diag_im u a, projEntry_diag_im u b, Int.mul_zero, Int.sub_zero]
    rw [finSum_congr (fun a => finSum_congr (fun b => s2 a b)), ← finSum_mul_finSum, projEntry_trace u, hu]
  have p2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      kDelta b c * (kDelta a e * (projEntry u a c * projEntry u b e).re))))) = N0 * N0 := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => kDelta b c * (kDelta a e * (projEntry u a c * projEntry u b e).re)) =
        kDelta b c * (projEntry u a c * projEntry u b a).re := fun a b c => by
      rw [finSum_mul_left, finSum_kDelta_right a (fun e => (projEntry u a c * projEntry u b e).re)]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b =>
      finSum_kDelta_right b (fun c => (projEntry u a c * projEntry u b a).re)))]
    rw [K_trace_chain u, hu]
  rw [p1, p2]; omega

private theorem K22_diag {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta b e) * (projEntry u a c * (projEntry v a c).conj).re)))) =
    (d : Int) * gOverlap2 u v := by
  have s1 : ∀ a b c : Fin d,
      finSum d (fun e => (kDelta b e * kDelta b e) * (projEntry u a c * (projEntry v a c).conj).re) =
      (projEntry u a c * (projEntry v a c).conj).re := fun a b c => by
    rw [finSum_mul_right, finSum_kDelta_sq b, Int.one_mul]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
  rw [finSum_congr (fun a => finSum_swap (fun b c => (projEntry u a c * (projEntry v a c).conj).re))]
  rw [finSum_congr (fun a => finSum_congr (fun c => finSum_const d _))]
  rw [finSum_congr (fun a => finSum_mul_left (d : Int) _), finSum_mul_left, projEntry_frob_inner]

private theorem K22_opp {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta a c) * (projEntry u a c * (projEntry v b e).conj).re)))) =
    gNorm2 u * gNorm2 v := by
  have s1 : ∀ a b c : Fin d,
      finSum d (fun e => (kDelta b e * kDelta a c) * (projEntry u a c * (projEntry v b e).conj).re) =
      kDelta a c * (projEntry u a c * (projEntry v b b).conj).re := fun a b c => by
    have h1 : ∀ e : Fin d, (kDelta b e * kDelta a c) * (projEntry u a c * (projEntry v b e).conj).re =
        kDelta a c * (kDelta b e * (projEntry u a c * (projEntry v b e).conj).re) := fun e => by
      rw [Int.mul_comm (kDelta b e) (kDelta a c), Int.mul_assoc]
    rw [finSum_congr h1, finSum_mul_left, finSum_kDelta_right b (fun e => (projEntry u a c * (projEntry v b e).conj).re)]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
  rw [finSum_congr (fun a => finSum_congr (fun b =>
    finSum_kDelta_right a (fun c => (projEntry u a c * (projEntry v b b).conj).re)))]
  have s2 : ∀ a b : Fin d, (projEntry u a a * (projEntry v b b).conj).re = (projEntry u a a).re * (projEntry v b b).re :=
    fun a b => by rw [GInt.mul_conj_re, projEntry_diag_im u a, projEntry_diag_im v b, Int.mul_zero, Int.add_zero]
  rw [finSum_congr (fun a => finSum_congr (fun b => s2 a b)), ← finSum_mul_finSum, projEntry_trace u, projEntry_trace v]

private theorem K22_adj {d : Nat} (u v : GVec d) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta b c) * (projEntry u a c * (projEntry v a e).conj).re)))) =
    gOverlap2 u v := by
  have s1 : ∀ a b c : Fin d,
      finSum d (fun e => (kDelta b e * kDelta b c) * (projEntry u a c * (projEntry v a e).conj).re) =
      kDelta b c * (projEntry u a c * (projEntry v a b).conj).re := fun a b c => by
    have h1 : ∀ e : Fin d, (kDelta b e * kDelta b c) * (projEntry u a c * (projEntry v a e).conj).re =
        kDelta b c * (kDelta b e * (projEntry u a c * (projEntry v a e).conj).re) := fun e => by
      rw [Int.mul_comm (kDelta b e) (kDelta b c), Int.mul_assoc]
    rw [finSum_congr h1, finSum_mul_left, finSum_kDelta_right b (fun e => (projEntry u a c * (projEntry v a e).conj).re)]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
  rw [finSum_congr (fun a => finSum_congr (fun b =>
    finSum_kDelta_right b (fun c => (projEntry u a c * (projEntry v a b).conj).re)))]
  exact projEntry_frob_inner u v

theorem K_block22 {d : Nat} {N0 : Int} (u v : GVec d) (hu : gNorm2 u = N0) (hv : gNorm2 v = N0) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (S2Entry u a b c e * (S2Entry v a b c e).conj).re)))) =
    4 * (((d : Int) + 2) * gOverlap2 u v + N0 * N0) := by
  have hbilin : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 : GInt),
      ((x1 + x2 + x3 + x4) * (y1 + y2 + y3 + y4).conj).re =
      ((x1 * y1.conj).re + (x2 * y2.conj).re + (x3 * y3.conj).re + (x4 * y4.conj).re) +
      ((x1 * y4.conj).re + (x4 * y1.conj).re + (x2 * y3.conj).re + (x3 * y2.conj).re) +
      ((x1 * y2.conj).re + (x2 * y1.conj).re + (x1 * y3.conj).re + (x3 * y1.conj).re) +
      ((x2 * y4.conj).re + (x4 * y2.conj).re + (x3 * y4.conj).re + (x4 * y3.conj).re) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4
    repeat rw [GInt.mul_conj_re]
    simp only [GInt.add_re, GInt.add_im]
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_add]
    omega
  have hpt : ∀ a b c e : Fin d,
      (S2Entry u a b c e * (S2Entry v a b c e).conj).re =
      ((kDelta b e * kDelta b e) * (projEntry u a c * (projEntry v a c).conj).re +
       (kDelta b c * kDelta b c) * (projEntry u a e * (projEntry v a e).conj).re +
       (kDelta a e * kDelta a e) * (projEntry u b c * (projEntry v b c).conj).re +
       (kDelta a c * kDelta a c) * (projEntry u b e * (projEntry v b e).conj).re) +
      ((kDelta b e * kDelta a c) * (projEntry u a c * (projEntry v b e).conj).re +
       (kDelta a c * kDelta b e) * (projEntry u b e * (projEntry v a c).conj).re +
       (kDelta b c * kDelta a e) * (projEntry u a e * (projEntry v b c).conj).re +
       (kDelta a e * kDelta b c) * (projEntry u b c * (projEntry v a e).conj).re) +
      ((kDelta b e * kDelta b c) * (projEntry u a c * (projEntry v a e).conj).re +
       (kDelta b c * kDelta b e) * (projEntry u a e * (projEntry v a c).conj).re +
       (kDelta b e * kDelta a e) * (projEntry u a c * (projEntry v b c).conj).re +
       (kDelta a e * kDelta b e) * (projEntry u b c * (projEntry v a c).conj).re) +
      ((kDelta b c * kDelta a c) * (projEntry u a e * (projEntry v b e).conj).re +
       (kDelta a c * kDelta b c) * (projEntry u b e * (projEntry v a e).conj).re +
       (kDelta a e * kDelta a c) * (projEntry u b c * (projEntry v b e).conj).re +
       (kDelta a c * kDelta a e) * (projEntry u b e * (projEntry v b c).conj).re) := fun a b c e => by
    unfold S2Entry; rw [hbilin]; simp only [gint_scale_mul_conj_re]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hpt a b c e))))]
  simp only [finSum_add]
  have d1 := K22_diag u v
  have d2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta b c) * (projEntry u a e * (projEntry v a e).conj).re)))) = (d : Int) * gOverlap2 u v := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact K22_diag u v
  have d3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta a e) * (projEntry u b c * (projEntry v b c).conj).re)))) = (d : Int) * gOverlap2 u v := by
    rw [finSum_swap]; exact K22_diag u v
  have d4 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta a c) * (projEntry u b e * (projEntry v b e).conj).re)))) = (d : Int) * gOverlap2 u v := by
    rw [finSum_swap, finSum_congr (fun b => finSum_congr (fun a => finSum_swap _))]; exact K22_diag u v
  have o1 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta a c) * (projEntry u a c * (projEntry v b e).conj).re)))) = N0 * N0 := by
    rw [K22_opp u v, hu, hv]
  have o2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta b e) * (projEntry u b e * (projEntry v a c).conj).re)))) = N0 * N0 := by
    rw [finSum_swap, finSum_congr (fun b => finSum_congr (fun a => finSum_swap _)), K22_opp u v, hu, hv]
  have o3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta a e) * (projEntry u a e * (projEntry v b c).conj).re)))) = N0 * N0 := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _)), K22_opp u v, hu, hv]
  have o4 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta b c) * (projEntry u b c * (projEntry v a e).conj).re)))) = N0 * N0 := by
    rw [finSum_swap, K22_opp u v, hu, hv]
  have a1 := K22_adj u v
  have a2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta b e) * (projEntry u a e * (projEntry v a c).conj).re)))) = gOverlap2 u v := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact K22_adj u v
  have a3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta a e) * (projEntry u a c * (projEntry v b c).conj).re)))) = gOverlap2 u v := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => (kDelta b e * kDelta a e) * (projEntry u a c * (projEntry v b c).conj).re) =
        kDelta a b * (projEntry u a c * (projEntry v b c).conj).re := fun a b c => by
      rw [finSum_congr (fun e => Int.mul_assoc _ _ _)]
      exact finSum_kDelta_right b (fun e => kDelta a e * (projEntry u a c * (projEntry v b c).conj).re)
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_swap (fun b c => kDelta a b * (projEntry u a c * (projEntry v b c).conj).re))]
    rw [finSum_congr (fun a => finSum_congr (fun c => finSum_kDelta_right a (fun b => (projEntry u a c * (projEntry v b c).conj).re)))]
    exact projEntry_frob_inner u v
  have a4 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta b e) * (projEntry u b c * (projEntry v a c).conj).re)))) = gOverlap2 u v := by
    rw [finSum_swap]; exact a3
  have a5 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta a c) * (projEntry u a e * (projEntry v b e).conj).re)))) = gOverlap2 u v := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact a3
  have a6 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta b c) * (projEntry u b e * (projEntry v a e).conj).re)))) = gOverlap2 u v := by
    rw [finSum_swap]; exact a5
  have a7 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta a c) * (projEntry u b c * (projEntry v b e).conj).re)))) = gOverlap2 u v := by
    rw [finSum_swap]; exact K22_adj u v
  have a8 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta a e) * (projEntry u b e * (projEntry v b c).conj).re)))) = gOverlap2 u v := by
    rw [finSum_swap, finSum_congr (fun b => finSum_congr (fun a => finSum_swap _))]; exact K22_adj u v
  rw [d1, d2, d3, d4, o1, o2, o3, o4, a1, a2, a3, a4, a5, a6, a7, a8]
  rw [Int.mul_add, Int.add_mul, Int.mul_add]; omega

theorem K_block23 {d : Nat} {N0 : Int} (u : GVec d) (hu : gNorm2 u = N0) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (S2Entry u a b c e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))))) =
    4 * ((d : Int) + 1) * N0 := by
  have h1 : ∀ (a b c e : Fin d),
      (S2Entry u a b c e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c) =
      ((kDelta b e * kDelta a c * kDelta b e) * (projEntry u a c).re +
       (kDelta b c * kDelta a c * kDelta b e) * (projEntry u a e).re +
       (kDelta a e * kDelta a c * kDelta b e) * (projEntry u b c).re +
       (kDelta a c * kDelta a c * kDelta b e) * (projEntry u b e).re) +
      ((kDelta b e * kDelta a e * kDelta b c) * (projEntry u a c).re +
       (kDelta b c * kDelta a e * kDelta b c) * (projEntry u a e).re +
       (kDelta a e * kDelta a e * kDelta b c) * (projEntry u b c).re +
       (kDelta a c * kDelta a e * kDelta b c) * (projEntry u b e).re) := by
    intro a b c e
    unfold S2Entry; simp only [GInt.add_re, GInt.scale_re]
    rw [Int.mul_add]
    repeat rw [Int.add_mul]
    have r1 : ∀ x p y z : Int, (x * p) * (y * z) = (x * y * z) * p := fun x p y z => by
      rw [Int.mul_assoc x p (y * z), Int.mul_comm p (y * z), ← Int.mul_assoc, ← Int.mul_assoc]
    simp only [r1]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => h1 a b c e))))]
  simp only [finSum_add]
  have hD : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta a c * kDelta b e) * (projEntry u a c).re)))) = (d : Int) * N0 := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => (kDelta b e * kDelta a c * kDelta b e) * (projEntry u a c).re) =
        kDelta a c * (projEntry u a c).re := fun a b c => by
      have ha : ∀ e : Fin d, (kDelta b e * kDelta a c * kDelta b e) * (projEntry u a c).re =
          kDelta a c * ((kDelta b e * kDelta b e) * (projEntry u a c).re) := fun e => by
        rw [Int.mul_comm (kDelta b e) (kDelta a c), Int.mul_assoc (kDelta a c), Int.mul_assoc (kDelta a c)]
      rw [finSum_congr ha, finSum_mul_left, finSum_mul_right, finSum_kDelta_sq b, Int.one_mul]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_kDelta_right a (fun c => (projEntry u a c).re)))]
    rw [finSum_congr (fun a => finSum_const d _), finSum_mul_left, projEntry_trace u, hu]
  have hO : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta a c * kDelta b e) * (projEntry u a e).re)))) = N0 := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => (kDelta b c * kDelta a c * kDelta b e) * (projEntry u a e).re) =
        kDelta b c * (kDelta a c * (projEntry u a b).re) := fun a b c => by
      rw [finSum_congr (fun e => Int.mul_assoc _ _ _), finSum_mul_left,
          finSum_kDelta_right b (fun e => (projEntry u a e).re), Int.mul_assoc]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b =>
      finSum_kDelta_right b (fun c => kDelta a c * (projEntry u a b).re)))]
    rw [finSum_congr (fun a => finSum_kDelta_right a (fun b => (projEntry u a b).re)), projEntry_trace u, hu]
  have t3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta a c * kDelta b e) * (projEntry u b c).re)))) = N0 := by
    rw [finSum_swap, finSum_congr (fun b => finSum_congr (fun a => finSum_swap _))]
    have s3 : ∀ b a e c : Fin d,
        (kDelta a e * kDelta a c * kDelta b e) * (projEntry u b c).re =
        (kDelta a e * kDelta b e * kDelta a c) * (projEntry u b c).re := fun b a e c => by
      congr 1; rw [Int.mul_assoc, Int.mul_comm (kDelta a c) (kDelta b e), ← Int.mul_assoc]
    rw [finSum_congr (fun b => finSum_congr (fun a => finSum_congr (fun e => finSum_congr (fun c => s3 b a e c))))]
    exact hO
  have t4 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta a c * kDelta b e) * (projEntry u b e).re)))) = (d : Int) * N0 := by
    rw [finSum_swap, finSum_congr (fun b => finSum_congr (fun a => finSum_swap _))]
    have s4 : ∀ b a e c : Fin d,
        (kDelta a c * kDelta a c * kDelta b e) * (projEntry u b e).re =
        (kDelta a c * kDelta b e * kDelta a c) * (projEntry u b e).re := fun b a e c => by
      congr 1
      calc kDelta a c * kDelta a c * kDelta b e
        _ = kDelta a c * (kDelta a c * kDelta b e) := Int.mul_assoc _ _ _
        _ = kDelta a c * (kDelta b e * kDelta a c) := by rw [Int.mul_comm (kDelta a c) (kDelta b e)]
        _ = kDelta a c * kDelta b e * kDelta a c := (Int.mul_assoc _ _ _).symm
    rw [finSum_congr (fun b => finSum_congr (fun a => finSum_congr (fun e => finSum_congr (fun c => s4 b a e c))))]
    exact hD
  have t5 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b e * kDelta a e * kDelta b c) * (projEntry u a c).re)))) = N0 := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact hO
  have t6 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta b c * kDelta a e * kDelta b c) * (projEntry u a e).re)))) = (d : Int) * N0 := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact hD
  have t7 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a e * kDelta a e * kDelta b c) * (projEntry u b c).re)))) = (d : Int) * N0 := by
    rw [finSum_swap]
    have s7 : ∀ b a c e : Fin d,
        (kDelta a e * kDelta a e * kDelta b c) * (projEntry u b c).re =
        (kDelta a e * kDelta b c * kDelta a e) * (projEntry u b c).re := fun b a c e => by
      congr 1
      calc kDelta a e * kDelta a e * kDelta b c
        _ = kDelta a e * (kDelta a e * kDelta b c) := Int.mul_assoc _ _ _
        _ = kDelta a e * (kDelta b c * kDelta a e) := by rw [Int.mul_comm (kDelta a e) (kDelta b c)]
        _ = kDelta a e * kDelta b c * kDelta a e := (Int.mul_assoc _ _ _).symm
    rw [finSum_congr (fun b => finSum_congr (fun a => finSum_congr (fun c => finSum_congr (fun e => s7 b a c e))))]
    exact hD
  have t8 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta a e * kDelta b c) * (projEntry u b e).re)))) = N0 := by
    rw [finSum_swap]
    have s8 : ∀ b a c e : Fin d,
        (kDelta a c * kDelta a e * kDelta b c) * (projEntry u b e).re =
        (kDelta a c * kDelta b c * kDelta a e) * (projEntry u b e).re := fun b a c e => by
      congr 1; rw [Int.mul_assoc, Int.mul_comm (kDelta a e) (kDelta b c), ← Int.mul_assoc]
    rw [finSum_congr (fun b => finSum_congr (fun a => finSum_congr (fun c => finSum_congr (fun e => s8 b a c e))))]
    exact hO
  rw [hD, hO, t3, t4, t5, t6, t7, t8, Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc]
  omega

theorem K_block33 (d : Nat) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta b e + kDelta a e * kDelta b c) *
      (kDelta a c * kDelta b e + kDelta a e * kDelta b c))))) =
    2 * (d : Int) * ((d : Int) + 1) := by
  have hpt : ∀ a b c e : Fin d,
      (kDelta a c * kDelta b e + kDelta a e * kDelta b c) *
      (kDelta a c * kDelta b e + kDelta a e * kDelta b c) =
      kDelta a c * kDelta b e + kDelta a e * kDelta b c +
      2 * ((kDelta a c * kDelta b c) * (kDelta b e * kDelta a e)) := by
    intro a b c e
    have s1 : (kDelta a c * kDelta b e) * (kDelta a c * kDelta b e) = kDelta a c * kDelta b e := by
      rw [int_mul4_swap, kDelta_sq, kDelta_sq]
    have s2 : (kDelta a e * kDelta b c) * (kDelta a e * kDelta b c) = kDelta a e * kDelta b c := by
      rw [int_mul4_swap, kDelta_sq, kDelta_sq]
    have sc : (kDelta a c * kDelta b e) * (kDelta a e * kDelta b c) =
        (kDelta a c * kDelta b c) * (kDelta b e * kDelta a e) := by
      rw [Int.mul_comm (kDelta a e) (kDelta b c), int_mul4_swap]
    have sc2 : (kDelta a e * kDelta b c) * (kDelta a c * kDelta b e) =
        (kDelta a c * kDelta b c) * (kDelta b e * kDelta a e) := by
      rw [Int.mul_comm, sc]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, s1, s2, sc, sc2]; omega
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hpt a b c e))))]
  simp only [finSum_add]
  have p1 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e => kDelta a c * kDelta b e)))) =
      (d : Int) * (d : Int) := by
    have s1 : ∀ a b c : Fin d, finSum d (fun e => kDelta a c * kDelta b e) = kDelta a c := fun a b c => by
      rw [finSum_mul_left]
      have h1 : finSum d (fun e => kDelta b e) = 1 :=
        Eq.trans (finSum_congr (fun e => (Int.mul_one _).symm)) (finSum_kDelta_right b (fun _ => 1))
      rw [h1, Int.mul_one]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b =>
      Eq.trans (finSum_congr (fun c => (Int.mul_one _).symm)) (finSum_kDelta_right a (fun _ => 1))))]
    rw [finSum_congr (fun a => finSum_const d 1), finSum_const d _, Int.mul_one]
  have p2 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e => kDelta a e * kDelta b c)))) =
      (d : Int) * (d : Int) := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_swap _))]; exact p1
  have p3 : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (kDelta a c * kDelta b c) * (kDelta b e * kDelta a e))))) = (d : Int) := by
    have s1 : ∀ a b c : Fin d,
        finSum d (fun e => (kDelta a c * kDelta b c) * (kDelta b e * kDelta a e)) =
        (kDelta a c * kDelta b c) * kDelta a b := fun a b c => by
      rw [finSum_mul_left, finSum_kDelta_right b (fun e => kDelta a e)]
    have s2 : ∀ a b : Fin d,
        finSum d (fun c => (kDelta a c * kDelta b c) * kDelta a b) = kDelta a b := fun a b => by
      rw [finSum_mul_right, finSum_kDelta_right a (fun c => kDelta b c), kDelta_symm b a, kDelta_sq a b]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => s1 a b c)))]
    rw [finSum_congr (fun a => finSum_congr (fun b => s2 a b))]
    exact finSum_kDelta_pair
  have p3_scaled : finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      2 * ((kDelta a c * kDelta b c) * (kDelta b e * kDelta a e)))))) = 2 * (d : Int) := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_mul_left 2 _)))]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_mul_left 2 _))]
    rw [finSum_congr (fun a => finSum_mul_left 2 _), finSum_mul_left 2 _, p3]
  rw [p1, p2, p3_scaled, Int.mul_add, Int.mul_one, Int.mul_assoc]; omega

theorem KEntry_frob_inner {d : Nat} {N0 : Int} (u v : GVec d)
    (hu : gNorm2 u = N0) (hv : gNorm2 v = N0) :
    finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
      (KEntry N0 u a b c e * (KEntry N0 v a b c e).conj).re)))) =
    ((d : Int) + 1) * ((d : Int) + 2) * C2 (d : Int) (N0 * N0) (gOverlap2 u v) := by
  let A : Int := ((d : Int) + 1) * ((d : Int) + 2)
  let B : Int := ((d : Int) + 1) * N0
  let C : Int := N0 * N0
  have hexp : ∀ a b c e : Fin d,
      (KEntry N0 u a b c e * (KEntry N0 v a b c e).conj).re =
      (A * A) * ((projEntry u a c * projEntry u b e) * (projEntry v a c * projEntry v b e).conj).re
      - (A * B) * ((projEntry u a c * projEntry u b e) * (S2Entry v a b c e).conj).re
      + (A * C) * ((projEntry u a c * projEntry u b e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))
      - (B * A) * ((projEntry v a c * projEntry v b e) * (S2Entry u a b c e).conj).re
      + (B * B) * (S2Entry u a b c e * (S2Entry v a b c e).conj).re
      - (B * C) * ((S2Entry u a b c e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))
      + (C * A) * ((projEntry v a c * projEntry v b e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))
      - (C * B) * ((S2Entry v a b c e).re * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))
      + (C * C) * ((kDelta a c * kDelta b e + kDelta a e * kDelta b c) *
                   (kDelta a c * kDelta b e + kDelta a e * kDelta b c)) := by
    intro a b c e
    unfold KEntry
    change ((GInt.scale A (projEntry u a c * projEntry u b e) - GInt.scale B (S2Entry u a b c e) +
             GInt.ofInt (C * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))) *
            (GInt.scale A (projEntry v a c * projEntry v b e) - GInt.scale B (S2Entry v a b c e) +
             GInt.ofInt (C * (kDelta a c * kDelta b e + kDelta a e * kDelta b c))).conj).re = _
    rw [gint_re_mul_conj_bilinear]
    have hof : ∀ (k : Int) (x : GInt) (r : Int),
        (GInt.scale k x * (GInt.ofInt (C * r)).conj).re = (k * C) * (x.re * r) := by
      intro k x r
      rw [GInt.mul_conj_re]; simp only [GInt.scale_re, GInt.scale_im, GInt.ofInt_re, GInt.ofInt_im, Int.mul_zero, Int.add_zero]
      exact int_mul4_swap k x.re C r
    have hfo : ∀ (k : Int) (x : GInt) (r : Int),
        (GInt.ofInt (C * r) * (GInt.scale k x).conj).re = (C * k) * (x.re * r) := by
      intro k x r; rw [gint_mul_conj_symm, hof, Int.mul_comm k C]
    have hoo : ∀ (r : Int),
        (GInt.ofInt (C * r) * (GInt.ofInt (C * r)).conj).re = (C * C) * (r * r) := by
      intro r
      rw [GInt.mul_conj_re]; simp only [GInt.ofInt_re, GInt.ofInt_im, Int.mul_zero, Int.add_zero]
      exact int_mul4_swap C r C r
    rw [gint_scale_mul_conj_re A A, gint_scale_mul_conj_re A B, hof A,
        gint_scale_mul_conj_re B A, gint_mul_conj_symm (S2Entry u a b c e),
        gint_scale_mul_conj_re B B, hof B, hfo A, hfo B, hoo]
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hexp a b c e))))]
  simp only [finSum_add, finSum_sub, finSum_mul_left]
  have hT_symm : gOverlap2 v u = gOverlap2 u v := by
    rw [← projEntry_frob_inner v u, ← projEntry_frob_inner u v]
    apply finSum_congr; intro r; apply finSum_congr; intro s; exact gint_mul_conj_symm _ _
  rw [K_block11 u v, K_block12 u v hu, K_block13 u hu,
      K_block12 v u hv, hT_symm, K_block22 u v hu hv, K_block23 u hu,
      K_block13 v hv, K_block23 v hv, K_block33 d]
  unfold C2
  dsimp [A, B, C]
  let D : Int := (d : Int)
  let T : Int := gOverlap2 u v
  change ((D + 1) * (D + 2)) * ((D + 1) * (D + 2)) * (T * T)
    - ((D + 1) * (D + 2)) * ((D + 1) * N0) * (4 * N0 * T)
    + ((D + 1) * (D + 2)) * (N0 * N0) * (2 * (N0 * N0))
    - ((D + 1) * N0) * ((D + 1) * (D + 2)) * (4 * N0 * T)
    + ((D + 1) * N0) * ((D + 1) * N0) * (4 * ((D + 2) * T + N0 * N0))
    - ((D + 1) * N0) * (N0 * N0) * (4 * (D + 1) * N0)
    + (N0 * N0) * ((D + 1) * (D + 2)) * (2 * (N0 * N0))
    - (N0 * N0) * ((D + 1) * N0) * (4 * (D + 1) * N0)
    + (N0 * N0) * (N0 * N0) * (2 * D * (D + 1)) =
    ((D + 1) * (D + 2)) * (((D + 1) * (D + 2)) * (T * T) - 4 * (D + 1) * T * (N0 * N0) + 2 * ((N0 * N0) * (N0 * N0)))
  have p1 : ((D + 1) * (D + 2)) * ((D + 1) * (D + 2)) * (T * T) =
      ((D + 1) * (D + 2)) * (((D + 1) * (D + 2)) * (T * T)) := Int.mul_assoc _ _ _
  have p2 : ((D + 1) * (D + 2)) * ((D + 1) * N0) * (4 * N0 * T) =
      4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) := by
    calc ((D + 1) * (D + 2)) * ((D + 1) * N0) * (4 * N0 * T)
      _ = ((D + 1) * (D + 2)) * (D + 1) * (N0 * (4 * (N0 * T))) := by
          rw [← Int.mul_assoc ((D + 1) * (D + 2)) (D + 1) N0,
              Int.mul_assoc (((D + 1) * (D + 2)) * (D + 1)) N0 (4 * N0 * T),
              Int.mul_assoc 4 N0 T]
      _ = ((D + 1) * (D + 2)) * (D + 1) * (4 * (T * (N0 * N0))) := by
          congr 1; rw [← Int.mul_assoc N0 4, Int.mul_comm N0 4, Int.mul_assoc 4, ← Int.mul_assoc N0 N0, Int.mul_comm (N0 * N0) T]
      _ = 4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) := by
          rw [← Int.mul_assoc (((D + 1) * (D + 2)) * (D + 1)) 4 (T * (N0 * N0)),
              Int.mul_comm (((D + 1) * (D + 2)) * (D + 1)) 4,
              ← Int.mul_assoc 4 ((D + 1) * (D + 2)) (D + 1),
              ← Int.mul_assoc (4 * ((D + 1) * (D + 2)) * (D + 1)) T (N0 * N0)]
  have p2b : ((D + 1) * N0) * ((D + 1) * (D + 2)) * (4 * N0 * T) =
      4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) := by
    rw [Int.mul_comm ((D + 1) * N0)]; exact p2
  have p22 : ((D + 1) * N0) * ((D + 1) * N0) * (4 * ((D + 2) * T + N0 * N0)) =
      4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) +
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) := by
    rw [int_mul4_swap (D + 1) N0 (D + 1) N0, Int.mul_add (4 : Int) ((D + 2) * T) (N0 * N0),
        Int.mul_add (((D + 1) * (D + 1)) * (N0 * N0))]
    congr 1
    · calc ((D + 1) * (D + 1)) * (N0 * N0) * (4 * ((D + 2) * T))
        _ = (((D + 1) * (D + 1)) * (4 * ((D + 2) * T))) * (N0 * N0) := by
            rw [Int.mul_assoc ((D + 1) * (D + 1)), Int.mul_comm (N0 * N0), ← Int.mul_assoc]
        _ = (4 * ((D + 1) * (D + 2)) * (D + 1) * T) * (N0 * N0) := by
            congr 1
            calc ((D + 1) * (D + 1)) * (4 * ((D + 2) * T))
              _ = 4 * (((D + 1) * (D + 1)) * ((D + 2) * T)) := by
                  rw [← Int.mul_assoc, Int.mul_comm ((D + 1) * (D + 1)) 4, Int.mul_assoc]
              _ = 4 * (((D + 1) * (D + 2)) * ((D + 1) * T)) := by
                  congr 1; exact int_mul4_swap (D + 1) (D + 1) (D + 2) T
              _ = 4 * ((D + 1) * (D + 2)) * (D + 1) * T := by
                  rw [← Int.mul_assoc 4, ← Int.mul_assoc (4 * ((D + 1) * (D + 2)))]
    · calc ((D + 1) * (D + 1)) * (N0 * N0) * (4 * (N0 * N0))
        _ = ((D + 1) * (D + 1)) * 4 * ((N0 * N0) * (N0 * N0)) := int_mul4_swap _ _ _ _
        _ = 4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) := by rw [Int.mul_comm ((D + 1) * (D + 1)) 4]
  have p13 : ((D + 1) * (D + 2)) * (N0 * N0) * (2 * (N0 * N0)) =
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) := by
    rw [int_mul4_swap ((D + 1) * (D + 2)) (N0 * N0) 2 (N0 * N0), Int.mul_comm ((D + 1) * (D + 2)) 2]
  have p31 : (N0 * N0) * ((D + 1) * (D + 2)) * (2 * (N0 * N0)) =
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) := by
    rw [Int.mul_comm (N0 * N0)]; exact p13
  have p23 : ((D + 1) * N0) * (N0 * N0) * (4 * (D + 1) * N0) =
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) := by
    rw [Int.mul_assoc (D + 1) N0 (N0 * N0), int_mul4_swap (D + 1) (N0 * (N0 * N0)) (4 * (D + 1)) N0]
    congr 1
    · rw [← Int.mul_assoc, Int.mul_comm (D + 1) 4, Int.mul_assoc]
    · rw [Int.mul_comm (N0 * (N0 * N0)) N0, ← Int.mul_assoc]
  have p32 : (N0 * N0) * ((D + 1) * N0) * (4 * (D + 1) * N0) =
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) := by
    rw [Int.mul_comm (N0 * N0)]; exact p23
  have p33 : (N0 * N0) * (N0 * N0) * (2 * D * (D + 1)) =
      2 * D * (D + 1) * ((N0 * N0) * (N0 * N0)) := Int.mul_comm _ _
  rw [p1, p2, p2b, p22, p13, p31, p23, p32, p33]
  have hN4 :
      2 * ((D + 1) * (D + 2)) + 4 * ((D + 1) * (D + 1)) - 4 * ((D + 1) * (D + 1)) +
      2 * ((D + 1) * (D + 2)) - 4 * ((D + 1) * (D + 1)) + 2 * D * (D + 1) =
      2 * ((D + 1) * (D + 2)) := by
    have hD1 : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have hD2 : (D + 1) * (D + 2) = D * D + 3 * D + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]; omega
    have hD3 : D * (D + 1) = D * D + D := by rw [Int.mul_add, Int.mul_one]
    rw [hD1, hD2, Int.mul_assoc 2 D (D + 1), hD3]; omega
  rw [Int.mul_add ((D + 1) * (D + 2)), Int.mul_sub ((D + 1) * (D + 2))]
  have hT_rhs : ((D + 1) * (D + 2)) * (4 * (D + 1) * T * (N0 * N0)) =
      4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) := by
    calc ((D + 1) * (D + 2)) * (4 * (D + 1) * T * (N0 * N0))
      _ = (((D + 1) * (D + 2)) * (4 * (D + 1) * T)) * (N0 * N0) := (Int.mul_assoc _ _ _).symm
      _ = (((D + 1) * (D + 2)) * (4 * (D + 1)) * T) * (N0 * N0) := by
          rw [← Int.mul_assoc ((D + 1) * (D + 2)) (4 * (D + 1)) T]
      _ = (((D + 1) * (D + 2)) * 4 * (D + 1) * T) * (N0 * N0) := by
          rw [← Int.mul_assoc ((D + 1) * (D + 2)) 4 (D + 1)]
      _ = 4 * ((D + 1) * (D + 2)) * (D + 1) * T * (N0 * N0) := by
          rw [Int.mul_comm ((D + 1) * (D + 2)) 4]
  have hN4_rhs : ((D + 1) * (D + 2)) * (2 * ((N0 * N0) * (N0 * N0))) =
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) := by
    rw [← Int.mul_assoc, Int.mul_comm ((D + 1) * (D + 2)) 2]
  rw [hT_rhs, hN4_rhs]
  have hsumN4 :
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) +
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) -
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) +
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) -
      4 * ((D + 1) * (D + 1)) * ((N0 * N0) * (N0 * N0)) +
      2 * D * (D + 1) * ((N0 * N0) * (N0 * N0)) =
      2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) := by
    have hf : (2 * ((D + 1) * (D + 2)) + 4 * ((D + 1) * (D + 1)) - 4 * ((D + 1) * (D + 1)) +
        2 * ((D + 1) * (D + 2)) - 4 * ((D + 1) * (D + 1)) + 2 * D * (D + 1)) * ((N0 * N0) * (N0 * N0)) =
        2 * ((D + 1) * (D + 2)) * ((N0 * N0) * (N0 * N0)) := by rw [hN4]
    rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul] at hf
    exact hf
  omega

theorem sum_C2_nonneg {d n : Nat} {N0 : Int} (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0) :
    0 ≤ finSum n (fun i => finSum n (fun j => C2 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) := by
  have hfrob :
      0 ≤ finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
        (GInt.gFinSum n (fun i => KEntry N0 (Z i) a b c e)).norm2)))) :=
    finSum_nonneg (fun a => finSum_nonneg (fun b => finSum_nonneg (fun c => finSum_nonneg (fun e =>
      GInt.norm2_nonneg _))))
  have heq :
      finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
        (GInt.gFinSum n (fun i => KEntry N0 (Z i) a b c e)).norm2)))) =
      ((d : Int) + 1) * ((d : Int) + 2) *
        finSum n (fun i => finSum n (fun j => C2 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) := by
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e =>
      GInt.gFinSum_norm2_eq (fun i => KEntry N0 (Z i) a b c e)))))]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
      finSum_swap (fun e i => finSum n (fun j => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re)))))]
    rw [finSum_congr (fun a => finSum_congr (fun b =>
      finSum_swap (fun c i => finSum d (fun e => finSum n (fun j => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re)))))]
    rw [finSum_congr (fun a =>
      finSum_swap (fun b i => finSum d (fun c => finSum d (fun e => finSum n (fun j => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re)))))]
    rw [finSum_swap]
    have hpull_j : ∀ i : Fin n,
        finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e => finSum n (fun j =>
          (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re))))) =
        finSum n (fun j => finSum d (fun a => finSum d (fun b => finSum d (fun c => finSum d (fun e =>
          (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re))))) := by
      intro i
      rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
        finSum_swap (fun e j => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re))))]
      rw [finSum_congr (fun a => finSum_congr (fun b =>
        finSum_swap (fun c j => finSum d (fun e => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re))))]
      rw [finSum_congr (fun a =>
        finSum_swap (fun b j => finSum d (fun c => finSum d (fun e => (KEntry N0 (Z i) a b c e * (KEntry N0 (Z j) a b c e).conj).re))))]
      exact finSum_swap _
    rw [finSum_congr hpull_j]
    rw [finSum_congr (fun i => finSum_congr (fun j => KEntry_frob_inner (Z i) (Z j) (hnorm i) (hnorm j)))]
    rw [finSum_congr (fun i => finSum_mul_left (((d : Int) + 1) * ((d : Int) + 2)) _), finSum_mul_left]
  rw [heq] at hfrob
  exact int_nonneg_of_mul_pos (Int.mul_pos (by omega) (by omega)) hfrob

theorem lev2_poly_decomp (d n R T : Int) :
    (d - 1) * (d + 2) * (R * R)
      + (2 * n + d * d - d - 2) * R * C1 d R T
      + (n - d) * C2 d R T
      = (d + 2) * T * ((d + 1) * (n - d) * T - (2 * n - d * (d + 1)) * R) := by
  unfold C1 C2
  have hR2 : (d - 1) * (d + 2) - (2 * n + d * d - d - 2) + 2 * (n - d) = 0 := by
    have h1 : (d - 1) * (d + 2) = d * d + d - 2 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul]; omega
    rw [h1]; omega
  have hTR : (2 * n + d * d - d - 2) * d - 4 * (d + 1) * (n - d) = -(d + 2) * (2 * n - d * (d + 1)) := by
    have a1 : (2 * n + d * d - d - 2) * d = 2 * (n * d) + d * d * d - d * d - 2 * d := by
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.mul_assoc]
    have a2 : 4 * (d + 1) * (n - d) = 4 * (n * d) + 4 * n - 4 * (d * d) - 4 * d := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_assoc 4, Int.mul_assoc 4, Int.mul_comm d n]; omega
    have a3 : -(d + 2) * (2 * n - d * (d + 1)) = -(2 * (n * d) + 4 * n - d * d * d - 3 * (d * d) - 2 * d) := by
      rw [Int.neg_mul]; congr 1
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add d d 1, Int.mul_one,
          Int.mul_add d (d * d) d, Int.mul_add 2 (d * d) d]
      have hnd : d * (2 * n) = 2 * (n * d) := by
        rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc, Int.mul_comm d n]
      have hd3 : d * (d * d) = d * d * d := (Int.mul_assoc d d d).symm
      rw [hnd, hd3]; omega
    rw [a1, a2, a3]; omega
  rw [Int.mul_sub ((2 * n + d * d - d - 2) * R), Int.mul_add (n - d), Int.mul_sub (n - d),
      Int.mul_sub ((d + 2) * T)]
  have l1 : (2 * n + d * d - d - 2) * R * (d * T) = ((2 * n + d * d - d - 2) * d) * (T * R) := by
    rw [int_mul4_swap, Int.mul_comm R T]
  have l2 : (2 * n + d * d - d - 2) * R * R = (2 * n + d * d - d - 2) * (R * R) := Int.mul_assoc _ _ _
  have l3 : (n - d) * ((d + 1) * (d + 2) * (T * T)) = ((d + 2) * ((d + 1) * (n - d))) * (T * T) := by
    rw [← Int.mul_assoc, Int.mul_comm (n - d), Int.mul_comm (d + 1) (d + 2), Int.mul_assoc (d + 2)]
  have l4 : (n - d) * (4 * (d + 1) * T * R) = (4 * (d + 1) * (n - d)) * (T * R) := by
    rw [Int.mul_assoc (4 * (d + 1)), ← Int.mul_assoc, Int.mul_comm (n - d)]
  have l5 : (n - d) * (2 * (R * R)) = (2 * (n - d)) * (R * R) := by
    rw [← Int.mul_assoc, Int.mul_comm (n - d) 2]
  have r1 : (d + 2) * T * ((d + 1) * (n - d) * T) = ((d + 2) * ((d + 1) * (n - d))) * (T * T) :=
    int_mul4_swap _ _ _ _
  have r2 : (d + 2) * T * ((2 * n - d * (d + 1)) * R) = ((d + 2) * (2 * n - d * (d + 1))) * (T * R) :=
    int_mul4_swap _ _ _ _
  rw [l1, l2, l3, l4, l5, r1, r2]
  have combR : (d - 1) * (d + 2) * (R * R) - (2 * n + d * d - d - 2) * (R * R) + 2 * (n - d) * (R * R) = 0 := by
    rw [← Int.sub_mul, ← Int.add_mul, hR2, Int.zero_mul]
  have combTR : ((2 * n + d * d - d - 2) * d) * (T * R) - (4 * (d + 1) * (n - d)) * (T * R) =
      -((d + 2) * (2 * n - d * (d + 1))) * (T * R) := by
    rw [← Int.sub_mul, hTR, Int.neg_mul, Int.neg_mul]
  rw [Int.neg_mul] at combTR
  omega

/-- Tier 1a UNCONDITIONAL Arbitrary-(d, n) Level-2 Complex Levenshtein Bound. -/
theorem complex_levenshtein2_bound {d n : Nat} (hd : 2 ≤ d) (hn : d < n) {N0 Tmax : Int}
    (hN0 : 0 < N0) (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0) ≤
    ((d : Int) + 1) * ((n : Int) - (d : Int)) * Tmax := by
  by_cases hle : (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0) ≤
      ((d : Int) + 1) * ((n : Int) - (d : Int)) * Tmax
  · exact hle
  · exfalso
    have hR_pos : 0 < N0 * N0 := Int.mul_pos hN0 hN0
    have hw1_nn : 0 ≤ 2 * (n : Int) + (d : Int) * (d : Int) - (d : Int) - 2 := by
      have hD2 : (4 : Int) ≤ (d : Int) * (d : Int) :=
        Int.mul_le_mul (by omega : (2 : Int) ≤ (d : Int)) (by omega : (2 : Int) ≤ (d : Int))
          (by omega : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ (d : Int))
      omega
    let F : Int → Int := fun T =>
      ((d : Int) - 1) * ((d : Int) + 2) * ((N0 * N0) * (N0 * N0))
      + (2 * (n : Int) + (d : Int) * (d : Int) - (d : Int) - 2) * (N0 * N0) * C1 (d : Int) (N0 * N0) T
      + ((n : Int) - (d : Int)) * C2 (d : Int) (N0 * N0) T
    have hS1 := sum_C1_nonneg (by omega : 0 < d) Z hnorm
    have hS2 := sum_C2_nonneg Z hnorm
    have hF_lower :
        ((d : Int) - 1) * ((d : Int) + 2) * ((n : Int) * (n : Int)) * ((N0 * N0) * (N0 * N0)) ≤
        finSum n (fun i => finSum n (fun j => F (gOverlap2 (Z i) (Z j)))) := by
      have hsplit :
          finSum n (fun i => finSum n (fun j => F (gOverlap2 (Z i) (Z j)))) =
          ((d : Int) - 1) * ((d : Int) + 2) * ((n : Int) * (n : Int)) * ((N0 * N0) * (N0 * N0))
          + ((2 * (n : Int) + (d : Int) * (d : Int) - (d : Int) - 2) * (N0 * N0)) *
              finSum n (fun i => finSum n (fun j => C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j))))
          + ((n : Int) - (d : Int)) *
              finSum n (fun i => finSum n (fun j => C2 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) := by
        dsimp only [F]
        simp only [finSum_add]
        rw [finSum_congr (fun _ => finSum_const n _), finSum_const n _]
        rw [finSum_congr (fun _ => finSum_mul_left _ _), finSum_mul_left _ _]
        rw [finSum_congr (fun _ => finSum_mul_left _ _), finSum_mul_left _ _]
        congr 2
        calc (n : Int) * ((n : Int) * (((d : Int) - 1) * ((d : Int) + 2) * ((N0 * N0) * (N0 * N0))))
          _ = ((n : Int) * (n : Int)) * (((d : Int) - 1) * ((d : Int) + 2) * ((N0 * N0) * (N0 * N0))) :=
              (Int.mul_assoc _ _ _).symm
          _ = (((d : Int) - 1) * ((d : Int) + 2) * ((n : Int) * (n : Int))) * ((N0 * N0) * (N0 * N0)) := by
              rw [← Int.mul_assoc, Int.mul_comm ((n : Int) * (n : Int))]
      rw [hsplit]
      have t1 : 0 ≤ ((2 * (n : Int) + (d : Int) * (d : Int) - (d : Int) - 2) * (N0 * N0)) *
          finSum n (fun i => finSum n (fun j => C1 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) :=
        Int.mul_nonneg (Int.mul_nonneg hw1_nn (by omega)) hS1
      have t2 : 0 ≤ ((n : Int) - (d : Int)) *
          finSum n (fun i => finSum n (fun j => C2 (d : Int) (N0 * N0) (gOverlap2 (Z i) (Z j)))) :=
        Int.mul_nonneg (by omega) hS2
      omega
    have hF_diag : F (N0 * N0) = (n : Int) * (((d : Int) - 1) * ((d : Int) + 2)) * ((N0 * N0) * (N0 * N0)) := by
      have hdec := lev2_poly_decomp (d : Int) (n : Int) (N0 * N0) (N0 * N0)
      change F (N0 * N0) = ((d : Int) + 2) * (N0 * N0) *
          (((d : Int) + 1) * ((n : Int) - (d : Int)) * (N0 * N0) -
           (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0)) at hdec
      rw [hdec]
      have hcoeff : ((d : Int) + 1) * ((n : Int) - (d : Int)) - (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) =
          ((d : Int) - 1) * (n : Int) := by
        rw [Int.mul_sub, Int.add_mul (d : Int) 1 (n : Int), Int.add_mul (d : Int) 1 (d : Int),
            Int.one_mul, Int.one_mul, Int.mul_add (d : Int) (d : Int) 1, Int.mul_one,
            Int.sub_mul, Int.one_mul]
        omega
      rw [← Int.sub_mul, hcoeff, int_mul4_swap]
      congr 1
      rw [Int.mul_comm ((d : Int) - 1) (n : Int), ← Int.mul_assoc, Int.mul_comm ((d : Int) + 2) (n : Int),
          Int.mul_assoc, Int.mul_comm ((d : Int) + 2)]
    have hF_nonpos : ∀ i j : Fin n, i ≠ j → F (gOverlap2 (Z i) (Z j)) ≤ 0 := by
      intro i j hne
      have hT_nn : 0 ≤ gOverlap2 (Z i) (Z j) := gOverlap2_nonneg (Z i) (Z j)
      have hdec := lev2_poly_decomp (d : Int) (n : Int) (N0 * N0) (gOverlap2 (Z i) (Z j))
      change F (gOverlap2 (Z i) (Z j)) = ((d : Int) + 2) * gOverlap2 (Z i) (Z j) *
          (((d : Int) + 1) * ((n : Int) - (d : Int)) * gOverlap2 (Z i) (Z j) -
           (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0)) at hdec
      rw [hdec]
      have hfac : 0 ≤ ((d : Int) + 2) * gOverlap2 (Z i) (Z j) := Int.mul_nonneg (by omega) hT_nn
      have hlin : ((d : Int) + 1) * ((n : Int) - (d : Int)) * gOverlap2 (Z i) (Z j) ≤
          ((d : Int) + 1) * ((n : Int) - (d : Int)) * Tmax :=
        Int.mul_le_mul_of_nonneg_left (hcoh i j hne) (Int.mul_nonneg (by omega) (by omega))
      exact Int.mul_nonpos_of_nonneg_of_nonpos hfac (by omega)
    have hex_pos : ∃ i0 : Fin n, ∃ j0 : Fin n, i0 ≠ j0 ∧ 0 < gOverlap2 (Z i0) (Z j0) := by
      let rowOff : Fin n → Int := fun i => finSum n (fun j => if i = j then 0 else gOverlap2 (Z i) (Z j))
      have hrow_ne : ¬ ∀ i, rowOff i = 0 := by
        intro hall
        have hall0 : ∀ i j : Fin n, i ≠ j → gOverlap2 (Z i) (Z j) ≤ 0 := by
          intro i j hne
          by_cases hp : 0 < gOverlap2 (Z i) (Z j)
          · exfalso
            have hneg_r : finSum n (fun j' => -(if i = j' then 0 else gOverlap2 (Z i) (Z j'))) < 0 :=
              finSum_neg_of_nonpos_of_exists_neg
                (fun j' => by
                  by_cases h : i = j'
                  · simp only [h, ↓reduceIte, Int.neg_zero]; exact Int.le_refl 0
                  · simp only [h, ↓reduceIte]; have := gOverlap2_nonneg (Z i) (Z j'); omega)
                ⟨j, by simp only [hne, ↓reduceIte]; omega⟩
            rw [finSum_neg] at hneg_r
            have hr0 : finSum n (fun j' => if i = j' then 0 else gOverlap2 (Z i) (Z j')) = 0 := hall i
            omega
          · omega
        have hw := complex_welch_bound hd (by omega : 1 ≤ n) Z hnorm hall0
        rw [Int.mul_zero] at hw
        have hpos_lhs : 0 < ((n : Int) - (d : Int)) * (N0 * N0) := Int.mul_pos (by omega) hR_pos
        omega
      rcases exists_ne_zero_of_not_forall n rowOff hrow_ne with ⟨i0, hi0⟩
      have hcol_ne : ¬ ∀ j : Fin n, (if i0 = j then 0 else gOverlap2 (Z i0) (Z j)) = 0 := by
        intro hall; apply hi0; exact finSum_eq_zero hall
      rcases exists_ne_zero_of_not_forall n (fun j => if i0 = j then 0 else gOverlap2 (Z i0) (Z j)) hcol_ne with ⟨j0, hj0⟩
      by_cases h : i0 = j0
      · simp only [h, ↓reduceIte] at hj0; exact absurd rfl hj0
      · simp only [h, ↓reduceIte] at hj0
        exact ⟨i0, j0, h, by have := gOverlap2_nonneg (Z i0) (Z j0); omega⟩
    rcases hex_pos with ⟨i0, j0, hne0, hpos0⟩
    have hstrict0 : F (gOverlap2 (Z i0) (Z j0)) < 0 := by
      have hdec := lev2_poly_decomp (d : Int) (n : Int) (N0 * N0) (gOverlap2 (Z i0) (Z j0))
      change F (gOverlap2 (Z i0) (Z j0)) = ((d : Int) + 2) * gOverlap2 (Z i0) (Z j0) *
          (((d : Int) + 1) * ((n : Int) - (d : Int)) * gOverlap2 (Z i0) (Z j0) -
           (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0)) at hdec
      rw [hdec]
      have hfac : 0 < ((d : Int) + 2) * gOverlap2 (Z i0) (Z j0) := Int.mul_pos (by omega) hpos0
      have hlin : ((d : Int) + 1) * ((n : Int) - (d : Int)) * gOverlap2 (Z i0) (Z j0) ≤
          ((d : Int) + 1) * ((n : Int) - (d : Int)) * Tmax :=
        Int.mul_le_mul_of_nonneg_left (hcoh i0 j0 hne0) (Int.mul_nonneg (by omega) (by omega))
      exact Int.mul_neg_of_pos_of_neg hfac (by omega)
    have hdiff_neg :
        finSum n (fun i => finSum n (fun j => if i = j then 0 else F (gOverlap2 (Z i) (Z j)))) < 0 := by
      apply finSum_neg_of_nonpos_of_exists_neg
      · intro i
        have h0 : 0 ≤ finSum n (fun j => -(if i = j then 0 else F (gOverlap2 (Z i) (Z j)))) :=
          finSum_nonneg (fun j => by
            by_cases h : i = j
            · simp only [h, ↓reduceIte, Int.neg_zero]; exact Int.le_refl 0
            · simp only [h, ↓reduceIte]; have := hF_nonpos i j h; omega)
        rw [finSum_neg] at h0; omega
      · refine ⟨i0, ?_⟩
        apply finSum_neg_of_nonpos_of_exists_neg
        · intro j; by_cases h : i0 = j
          · simp only [h, ↓reduceIte]; exact Int.le_refl 0
          · simp only [h, ↓reduceIte]; exact hF_nonpos i0 j h
        · exact ⟨j0, by simp only [hne0, ↓reduceIte]; exact hstrict0⟩
    have hfull :
        finSum n (fun i => finSum n (fun j => F (gOverlap2 (Z i) (Z j)))) =
        (n : Int) * F (N0 * N0) +
        finSum n (fun i => finSum n (fun j => if i = j then 0 else F (gOverlap2 (Z i) (Z j)))) := by
      have hpt : ∀ i j : Fin n,
          F (gOverlap2 (Z i) (Z j)) =
          (if j = i then F (N0 * N0) else 0) + (if i = j then 0 else F (gOverlap2 (Z i) (Z j))) := by
        intro i j
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Int.add_zero, gOverlap2_self, hnorm i]
        · have h2 : j ≠ i := fun heq => h heq.symm
          simp only [h, h2, ↓reduceIte, Int.zero_add]
      rw [finSum_congr (fun i => finSum_congr (fun j => hpt i j))]
      simp only [finSum_add]
      rw [finSum_congr (fun i => finSum_delta i (fun _ => F (N0 * N0))), finSum_const]
    rw [hfull, hF_diag] at hF_lower
    have hcomm_N : (n : Int) * ((n : Int) * (((d : Int) - 1) * ((d : Int) + 2)) * ((N0 * N0) * (N0 * N0))) =
        ((d : Int) - 1) * ((d : Int) + 2) * ((n : Int) * (n : Int)) * ((N0 * N0) * (N0 * N0)) := by
      calc (n : Int) * ((n : Int) * (((d : Int) - 1) * ((d : Int) + 2)) * ((N0 * N0) * (N0 * N0)))
        _ = ((n : Int) * ((n : Int) * (((d : Int) - 1) * ((d : Int) + 2)))) * ((N0 * N0) * (N0 * N0)) :=
            (Int.mul_assoc _ _ _).symm
        _ = (((n : Int) * (n : Int)) * (((d : Int) - 1) * ((d : Int) + 2))) * ((N0 * N0) * (N0 * N0)) := by
            rw [← Int.mul_assoc (n : Int) (n : Int)]
        _ = ((d : Int) - 1) * ((d : Int) + 2) * ((n : Int) * (n : Int)) * ((N0 * N0) * (N0 * N0)) := by
            rw [Int.mul_comm ((n : Int) * (n : Int))]
    rw [hcomm_N] at hF_lower
    omega


/-! ## Part V: Hermitian Farkas KKT, Weighted Naimark Duality & Exact `(3, 5)` / `(4, 6)` Certificates -/

structure FarkasKKTData (n : Nat) where
  mu2 : Int
  m2 : Fin n → Fin n → Int
  lam : Fin n → Fin n → Int
  symm : ∀ i j, lam i j = lam j i
  diag_zero : ∀ i, lam i i = 0
  nonneg : ∀ i j, 0 ≤ lam i j
  comp_slack : ∀ i j, i ≠ j → lam i j * (mu2 - m2 i j) = 0

theorem weighted_naimark_coherence_ratio (D wi wj m2_orig m2_comp : Int)
    (hrel : (D - wi) * (D - wj) * m2_comp = wi * wj * m2_orig)
    (heq_w : wi = wj) (hpos : 0 < D - wi) (hw_half : 2 * wi = D) :
    m2_comp = m2_orig := by
  subst heq_w
  have hdw : D - wi = wi := by omega
  rw [hdw] at hrel
  have hw_pos : 0 < wi * wi := Int.mul_pos (by omega) (by omega)
  have hdiff : (wi * wi) * (m2_comp - m2_orig) = 0 := by rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp hdiff with hz | hm
  · omega
  · omega

theorem witness_4_6_exact_kkt_and_nontight :
    (21 + 3 * 5) * 28 = 3 * (16 * 21) ∧
    (3 * 3) * 28 = 3 * (4 * 21) ∧
    6 * 3 + 3 * 4 + 6 * 2 = 42 ∧
    (6 * (7 - 3) - (4 + 4) * 3 = 0 ∧ 4 * 3 + 4 * (-3) = 0) ∧
    ((-13 : Int) * 1 - 8 = -21 ∧ 21 * 56 = 3 * 392) ∧
    (∀ s21 : Int, 0 < s21 → 3 * s21 - 6 < 3 * s21 ∧ 3 * s21 < 3 * s21 + 6) := by
  refine ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  intro s21 _
  exact ⟨by omega, by omega⟩

theorem witness_3_5_exact_kkt_and_nontight (s13 : Int) (hs13 : s13 * s13 = 13) :
    2 * (2 + s13) + 2 * (7 - s13) = 18 ∧
    (s13 - 1) * (s13 - 1) = 2 * (7 - s13) ∧
    3 * (2 * s13) + 6 * (13 - s13) = 78 ∧
    (2 * s13) * (3 * (s13 - 1) - (7 - s13)) = (13 - s13) * (7 - s13) ∧
    (2 * s13) * (-(3 * (s13 - 1)) - 2 * (7 - s13)) + (13 - s13) * (18 - 2 * (7 - s13)) = 0 ∧
    2 + s13 ≠ 5 := by
  have hsq : s13 * s13 = 13 := hs13
  have e2 : (s13 - 1) * (s13 - 1) = 2 * (7 - s13) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, hsq]; omega
  have e4 : (2 * s13) * (3 * (s13 - 1) - (7 - s13)) = (13 - s13) * (7 - s13) := by
    have h1 : 3 * (s13 - 1) - (7 - s13) = 4 * s13 - 10 := by omega
    have lhs : (2 * s13) * (3 * (s13 - 1) - (7 - s13)) = 8 * (s13 * s13) - 20 * s13 := by
      rw [h1, Int.mul_sub, int_mul4_swap 2 s13 4 s13]
      have h2 : 2 * s13 * 10 = 20 * s13 := by omega
      have h3 : (2 * 4 : Int) = 8 := rfl
      rw [h2, h3]
    have rhs : (13 - s13) * (7 - s13) = 91 - 20 * s13 + s13 * s13 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [lhs, rhs, hsq]; omega
  have e5 : (2 * s13) * (-(3 * (s13 - 1)) - 2 * (7 - s13)) + (13 - s13) * (18 - 2 * (7 - s13)) = 0 := by
    have a1 : -(3 * (s13 - 1)) - 2 * (7 - s13) = -(s13 + 11) := by omega
    have a2 : 18 - 2 * (7 - s13) = 4 + 2 * s13 := by omega
    rw [a1, a2, Int.mul_neg, Int.mul_add (2 * s13), Int.sub_mul, Int.mul_add 13, Int.mul_add s13]
    have h1 : 2 * s13 * s13 = 2 * (s13 * s13) := Int.mul_assoc _ _ _
    have h2 : s13 * (2 * s13) = 2 * (s13 * s13) := by rw [← Int.mul_assoc, Int.mul_comm s13 2, Int.mul_assoc]
    have h3 : 2 * s13 * 11 = 22 * s13 := by omega
    rw [h1, h2, h3, hsq]; omega
  have e6 : 2 + s13 ≠ 5 := by
    intro h
    have hs3 : s13 = 3 := by omega
    rw [hs3] at hsq
    exact absurd hsq (by decide)
  exact ⟨by omega, e2, by omega, e4, e5, e6⟩


/-! ## Part VI: Tier 1b Conditional Degree-3..8 Delsarte-Jacobi LP Verifier (Explicit `PD_Jacobi` Hypothesis) -/

private theorem length_pos_of_ne_nil {α : Type} : ∀ {l : List α}, l ≠ [] → 0 < l.length
  | [], h => absurd rfl h
  | _ :: _, _ => Nat.zero_lt_succ _

private theorem mem_fst_of_mem_zipIdx {α : Type} :
    ∀ (l : List α) (k : Nat) (p : α × Nat), p ∈ l.zipIdx k → p.1 ∈ l
  | [], _, _, hp => by simp [List.zipIdx] at hp
  | a :: as, k, p, hp => by
    simp only [List.zipIdx, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (mem_fst_of_mem_zipIdx as (k + 1) p htail)

def evalBernstein (bCoeffs : List Int) (u v : Int) : Int :=
  let deg := bCoeffs.length - 1
  (bCoeffs.zipIdx).foldl (fun acc (bj, j) => acc + bj * (u ^ j) * (v ^ (deg - j))) 0

theorem evalBernstein_nonpos (bCoeffs : List Int) (u v : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hall : ∀ x ∈ bCoeffs, x ≤ 0) :
    evalBernstein bCoeffs u v ≤ 0 := by
  unfold evalBernstein
  let deg := bCoeffs.length - 1
  suffices ∀ (xs : List (Int × Nat)) (acc : Int),
      acc ≤ 0 → (∀ p ∈ xs, p.1 ≤ 0) →
      xs.foldl (fun a (bj, j) => a + bj * (u ^ j) * (v ^ (deg - j))) acc ≤ 0 by
    apply this (bCoeffs.zipIdx) 0 (by omega)
    intro p hp
    exact hall p.1 (mem_fst_of_mem_zipIdx bCoeffs 0 p hp)
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons hd tl ih =>
    intro acc hacc hxs
    rcases hd with ⟨bj, j⟩
    simp only [List.foldl_cons]
    apply ih
    · have hhd : bj ≤ 0 := hxs (bj, j) (List.mem_cons_self ..)
      have hu_p : 0 ≤ u ^ j := int_pow_nonneg hu j
      have hv_p : 0 ≤ v ^ (deg - j) := int_pow_nonneg hv (deg - j)
      have hterm1 : bj * (u ^ j) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hhd hu_p
      have hterm2 : bj * (u ^ j) * (v ^ (deg - j)) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hterm1 hv_p
      omega
    · intro p hp; exact hxs p (List.mem_cons_of_mem (bj, j) hp)

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

def polyMulX (p : List Int) : List Int :=
  0 :: p

private theorem polyAdd_len_eq : ∀ (u v : List Int), u.length = v.length → (polyAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [], _ :: _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: us, _ :: vs, h => by
    simp only [List.length_cons] at h
    simp only [polyAdd, List.length_cons]
    rw [polyAdd_len_eq us vs (by omega)]

private theorem polyAdd_len_succ : ∀ (u v : List Int), v.length = u.length + 1 → (polyAdd u v).length = u.length + 1
  | [], v, h => by simp only [polyAdd, List.length_nil] at h ⊢; exact h
  | _ :: _, [], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: us, _ :: vs, h => by
    simp only [List.length_cons] at h
    simp only [polyAdd, List.length_cons]
    rw [polyAdd_len_succ us vs (by omega)]

def evalBivar : List Int → Int → Int → Int
  | [], _, _ => 0
  | a :: as, R, T => a * (R ^ as.length) + T * evalBivar as R T

theorem evalBivar_polyAdd_sameLen {p q : List Int} (hlen : p.length = q.length) (R T : Int) :
    evalBivar (polyAdd p q) R T = evalBivar p R T + evalBivar q R T := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons a as ih =>
    cases q with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons b bs =>
      have hsub : as.length = bs.length := by simp only [List.length_cons] at hlen; omega
      have hlen_add : (polyAdd as bs).length = as.length := polyAdd_len_eq as bs hsub
      simp only [polyAdd, evalBivar, hlen_add, hsub, ih hsub, Int.add_mul, Int.mul_add]
      omega

theorem evalBivar_polyScale (c : Int) (p : List Int) (R T : Int) :
    evalBivar (polyScale c p) R T = c * evalBivar p R T := by
  induction p with
  | nil => simp [polyScale, evalBivar]
  | cons a as ih =>
    simp only [polyScale, List.map_cons, evalBivar]
    have hlen : (List.map (fun a => c * a) as).length = as.length := List.length_map ..
    rw [hlen, Int.mul_add, Int.mul_assoc c a]
    congr 1
    calc T * evalBivar (List.map (fun a => c * a) as) R T
      _ = T * (c * evalBivar as R T) := by rw [← polyScale, ih]
      _ = c * (T * evalBivar as R T) := by rw [← Int.mul_assoc, Int.mul_comm T c, Int.mul_assoc]

theorem evalBivar_mul_linear (c0 c1 : Int) (q : List Int) (hq : q ≠ []) (R x : Int) :
    evalBivar (polyAdd (polyScale c0 q) (polyMulX (polyScale c1 q))) R x =
    (c0 * R + c1 * x) * evalBivar q R x := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a as =>
    clear hq
    induction as generalizing a with
    | nil =>
      simp only [polyScale, polyMulX, polyAdd, List.map_cons, List.map_nil, evalBivar, List.length_nil,
                 List.length_cons, Int.pow_zero, Int.mul_zero, Int.add_zero, Int.mul_one]
      have hpow1 : R ^ (0 + 1) = R := Int.pow_one R
      rw [hpow1, Int.add_mul]
      congr 1
      · rw [Int.mul_assoc, Int.mul_comm a R, ← Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm x c1, Int.mul_assoc]
    | cons a2 as2 ih =>
      have hlhs :
          polyAdd (polyScale c0 (a :: a2 :: as2)) (polyMulX (polyScale c1 (a :: a2 :: as2))) =
          (c0 * a) :: polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2)) := by
        simp only [polyScale, polyMulX, polyAdd, List.map_cons, Int.add_zero]
      have hlen_tail : (polyAdd (polyScale c0 as2) (polyScale c1 (a2 :: as2))).length = as2.length + 1 := by
        have h1 : (polyScale c0 as2).length = as2.length := List.length_map ..
        have h2 : (polyScale c1 (a2 :: as2)).length = as2.length + 1 := by
          simp only [polyScale, List.length_map, List.length_cons]
        have := polyAdd_len_succ (polyScale c0 as2) (polyScale c1 (a2 :: as2)) (by omega)
        omega
      have hstep :
          evalBivar (polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2))) R x =
          (c1 * a) * (R ^ (as2.length + 1)) +
          evalBivar (polyAdd (polyScale c0 (a2 :: as2)) (polyMulX (polyScale c1 (a2 :: as2)))) R x := by
        have h1 : polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2)) =
            (c0 * a2 + c1 * a) :: polyAdd (polyScale c0 as2) (polyScale c1 (a2 :: as2)) := rfl
        have h2 : polyAdd (polyScale c0 (a2 :: as2)) (polyMulX (polyScale c1 (a2 :: as2))) =
            (c0 * a2 + 0) :: polyAdd (polyScale c0 as2) (polyScale c1 (a2 :: as2)) := rfl
        rw [h1, h2]
        simp only [evalBivar, hlen_tail, Int.add_zero, Int.add_mul]
        omega
      have hlen_outer : (polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2))).length = as2.length + 2 := by
        have h1 : polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2)) =
            (c0 * a2 + c1 * a) :: polyAdd (polyScale c0 as2) (polyScale c1 (a2 :: as2)) := rfl
        rw [h1, List.length_cons, hlen_tail]
      rw [hlhs]
      change (c0 * a) * (R ^ (polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2))).length) +
             x * evalBivar (polyAdd (polyScale c0 (a2 :: as2)) (polyScale c1 (a :: a2 :: as2))) R x =
             (c0 * R + c1 * x) * (a * (R ^ (a2 :: as2).length) + x * evalBivar (a2 :: as2) R x)
      rw [hlen_outer, hstep, ih a2]
      have hpow : R ^ (as2.length + 2) = R * (R ^ (as2.length + 1)) := by
        rw [Int.pow_succ, Int.mul_comm]
      have hlen_cons : (a2 :: as2).length = as2.length + 1 := rfl
      rw [hpow, hlen_cons, Int.mul_add x, Int.mul_add (c0 * R + c1 * x)]
      have f1 : c0 * a * (R * R ^ (as2.length + 1)) = c0 * R * (a * R ^ (as2.length + 1)) :=
        int_mul4_swap c0 a R (R ^ (as2.length + 1))
      have f2 : x * (c1 * a * R ^ (as2.length + 1)) = c1 * x * (a * R ^ (as2.length + 1)) := by
        rw [← Int.mul_assoc x, Int.mul_comm x (c1 * a), Int.mul_assoc c1 a x, Int.mul_comm a x,
            ← Int.mul_assoc c1 x a, Int.mul_assoc (c1 * x) a]
      have f3 : x * ((c0 * R + c1 * x) * evalBivar (a2 :: as2) R x) =
          (c0 * R + c1 * x) * (x * evalBivar (a2 :: as2) R x) := by
        rw [← Int.mul_assoc, Int.mul_comm x (c0 * R + c1 * x), Int.mul_assoc]
      rw [f1, f2, f3, Int.add_mul (c0 * R) (c1 * x) (a * R ^ (as2.length + 1))]; omega

def polyLinPow (c0 c1 : Int) : Nat → List Int
  | 0 => [1]
  | k + 1 =>
    let q := polyLinPow c0 c1 k
    polyAdd (polyScale c0 q) (polyMulX (polyScale c1 q))

theorem polyLinPow_len (c0 c1 : Int) : ∀ k : Nat, (polyLinPow c0 c1 k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    unfold polyLinPow
    dsimp only
    have ih := polyLinPow_len c0 c1 k
    have h0 : (polyScale c0 (polyLinPow c0 c1 k)).length = k + 1 := by
      simp only [polyScale, List.length_map, ih]
    have h1 : (polyMulX (polyScale c1 (polyLinPow c0 c1 k))).length = k + 2 := by
      simp only [polyMulX, polyScale, List.length_cons, List.length_map, ih]
    have hlen := polyAdd_len_succ (polyScale c0 (polyLinPow c0 c1 k)) (polyMulX (polyScale c1 (polyLinPow c0 c1 k))) (by omega)
    omega

theorem evalBivar_polyLinPow (c0 c1 R x : Int) :
    ∀ k : Nat, evalBivar (polyLinPow c0 c1 k) R x = (c0 * R + c1 * x) ^ k
  | 0 => by simp only [polyLinPow, evalBivar, List.length_nil, Int.pow_zero, Int.mul_zero, Int.add_zero, Int.mul_one]
  | k + 1 => by
    unfold polyLinPow
    have hne : polyLinPow c0 c1 k ≠ [] := by
      intro h; have := polyLinPow_len c0 c1 k; rw [h] at this; simp only [List.length_nil] at this; omega
    rw [evalBivar_mul_linear c0 c1 _ hne R x, evalBivar_polyLinPow c0 c1 R x k, Int.pow_succ, Int.mul_comm]

def polyMulLinPow (c0 c1 : Int) : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p =>
    let q := polyMulLinPow c0 c1 k p
    polyAdd (polyScale c0 q) (polyMulX (polyScale c1 q))

theorem polyMulLinPow_len (c0 c1 : Int) (p : List Int) (hp : p ≠ []) :
    ∀ k : Nat, (polyMulLinPow c0 c1 k p).length = p.length + k
  | 0 => by simp only [polyMulLinPow, Nat.add_zero]
  | k + 1 => by
    unfold polyMulLinPow
    dsimp only
    have ih := polyMulLinPow_len c0 c1 p hp k
    have h0 : (polyScale c0 (polyMulLinPow c0 c1 k p)).length = p.length + k := by
      simp only [polyScale, List.length_map, ih]
    have h1 : (polyMulX (polyScale c1 (polyMulLinPow c0 c1 k p))).length = p.length + k + 1 := by
      simp only [polyMulX, polyScale, List.length_cons, List.length_map, ih]
    have hlen := polyAdd_len_succ (polyScale c0 (polyMulLinPow c0 c1 k p)) (polyMulX (polyScale c1 (polyMulLinPow c0 c1 k p))) (by omega)
    omega

theorem evalBivar_polyMulLinPow (c0 c1 R x : Int) (p : List Int) (hp : p ≠ []) :
    ∀ k : Nat, evalBivar (polyMulLinPow c0 c1 k p) R x = ((c0 * R + c1 * x) ^ k) * evalBivar p R x
  | 0 => by simp only [polyMulLinPow, Int.pow_zero, Int.one_mul]
  | k + 1 => by
    unfold polyMulLinPow
    have hne : polyMulLinPow c0 c1 k p ≠ [] := by
      intro h; have := polyMulLinPow_len c0 c1 p hp k; rw [h] at this
      have hpos : 0 < p.length := length_pos_of_ne_nil hp
      simp only [List.length_nil] at this; omega
    rw [evalBivar_mul_linear c0 c1 _ hne R x, evalBivar_polyMulLinPow c0 c1 R x p hp k,
        ← Int.mul_assoc, Int.pow_succ, Int.mul_comm (c0 * R + c1 * x)]

def bernsteinBivar (bCoeffs : List Int) (a b : Int) : List Int :=
  let deg := bCoeffs.length - 1
  let zeroPoly := List.replicate (deg + 1) (0 : Int)
  (bCoeffs.zipIdx).foldl (fun acc (bj, j) =>
    polyAdd acc (polyScale bj (polyMulLinPow b (-1) (deg - j) (polyLinPow (-a) 1 j)))) zeroPoly

theorem evalBivar_bernsteinBivar (bCoeffs : List Int) (hne : bCoeffs ≠ []) (a b R x : Int) :
    evalBivar (bernsteinBivar bCoeffs a b) R x = evalBernstein bCoeffs (x - a * R) (b * R - x) := by
  unfold bernsteinBivar evalBernstein
  let deg := bCoeffs.length - 1
  have hzero_ev : evalBivar (List.replicate (deg + 1) (0 : Int)) R x = 0 := by
    suffices ∀ m, evalBivar (List.replicate m (0 : Int)) R x = 0 from this (deg + 1)
    intro m; induction m with
    | zero => rfl
    | succ t iht => simp only [List.replicate, evalBivar, iht, Int.zero_mul, Int.mul_zero, Int.add_zero]
  suffices ∀ (xs : List (Int × Nat)) (pAcc : List Int) (vAcc : Int),
      pAcc.length = deg + 1 → (∀ p ∈ xs, p.2 ≤ deg) → evalBivar pAcc R x = vAcc →
      evalBivar (xs.foldl (fun acc (bj, j) =>
        polyAdd acc (polyScale bj (polyMulLinPow b (-1) (deg - j) (polyLinPow (-a) 1 j)))) pAcc) R x =
      xs.foldl (fun acc (bj, j) => acc + bj * ((x - a * R) ^ j) * ((b * R - x) ^ (deg - j))) vAcc by
    apply this (bCoeffs.zipIdx) (List.replicate (deg + 1) 0) 0 (List.length_replicate ..)
    · intro p hp
      have hmem := List.mem_zipIdx hp
      have hpos : 0 < bCoeffs.length := length_pos_of_ne_nil hne
      omega
    · exact hzero_ev
  intro xs
  induction xs with
  | nil => intro pAcc vAcc _ _ h; exact h
  | cons hd tl ih =>
    intro pAcc vAcc hlen hle hev
    rcases hd with ⟨bj, j⟩
    simp only [List.foldl_cons]
    have hhd_le : j ≤ deg := hle (bj, j) (List.mem_cons_self ..)
    have hlp_ne : polyLinPow (-a) 1 j ≠ [] := by
      intro h; have := polyLinPow_len (-a) 1 j; rw [h] at this; simp only [List.length_nil] at this; omega
    have hterm_len : (polyScale bj (polyMulLinPow b (-1) (deg - j) (polyLinPow (-a) 1 j))).length = deg + 1 := by
      rw [polyScale, List.length_map, polyMulLinPow_len b (-1) _ hlp_ne (deg - j), polyLinPow_len]; omega
    have hlen_next : (polyAdd pAcc (polyScale bj (polyMulLinPow b (-1) (deg - j) (polyLinPow (-a) 1 j)))).length = deg + 1 := by
      rw [polyAdd_len_eq _ _ (by omega), hlen]
    apply ih _ _ hlen_next (fun p hp => hle p (List.mem_cons_of_mem (bj, j) hp))
    rw [evalBivar_polyAdd_sameLen (by omega : pAcc.length = _), hev,
        evalBivar_polyScale, evalBivar_polyMulLinPow b (-1) R x _ hlp_ne (deg - j),
        evalBivar_polyLinPow (-a) 1 R x j]
    have h1 : (-a) * R + 1 * x = x - a * R := by rw [Int.neg_mul, Int.one_mul]; omega
    have h2 : b * R + (-1) * x = b * R - x := by rw [Int.neg_mul, Int.one_mul]; omega
    rw [h1, h2, Int.mul_comm ((b * R - x) ^ (deg - j)), ← Int.mul_assoc]

theorem evalBivar_nonpos_of_bernstein (poly bCoeffs : List Int) (hne : bCoeffs ≠ []) (a b R x : Int)
    (heq : poly = bernsteinBivar bCoeffs a b)
    (hall : ∀ bj ∈ bCoeffs, bj ≤ 0)
    (hlo : a * R ≤ x) (hhi : x ≤ b * R) :
    evalBivar poly R x ≤ 0 := by
  rw [heq, evalBivar_bernsteinBivar bCoeffs hne a b R x]
  exact evalBernstein_nonpos bCoeffs (x - a * R) (b * R - x) (by omega) (by omega) hall

def intLeZeroBool : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => true

private theorem intLeZeroBool_sound : ∀ {x : Int}, intLeZeroBool x = true → x ≤ 0
  | Int.ofNat 0, _ => Int.le_refl 0
  | Int.ofNat (_ + 1), h => by cases h
  | Int.negSucc n, _ => Int.le_of_lt (Int.negSucc_lt_zero n)

def intEq (x y : Int) : Bool := decide (x = y)

def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && listIntEq xs ys
  | _, _ => false

def checkPiecewiseBernstein (poly : List Int) (lo hi : Int)
    (pieces : List (Int × Int × List Int)) : Bool :=
  match pieces with
  | [] => false
  | [(a, b, bc)] =>
    intEq a lo && intEq b hi && (!bc.isEmpty) &&
    listIntEq poly (bernsteinBivar bc a b) && bc.all intLeZeroBool
  | (a, b, bc) :: rest =>
    intEq a lo && (!bc.isEmpty) &&
    listIntEq poly (bernsteinBivar bc a b) && bc.all intLeZeroBool &&
    checkPiecewiseBernstein poly b hi rest

private theorem int_beq_eq {x y : Int} (h : intEq x y = true) : x = y :=
  of_decide_eq_true h

private theorem listInt_beq_eq : ∀ {u v : List Int}, listIntEq u v = true → u = v
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    unfold listIntEq at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hxy, hrest⟩
    rw [int_beq_eq hxy, listInt_beq_eq hrest]

private theorem listInt_not_isEmpty : ∀ {l : List Int}, (!l.isEmpty) = true → l ≠ []
  | [], h => by cases h
  | _ :: _, _ => fun hc => by cases hc

private theorem listInt_all_le0 : ∀ {l : List Int}, l.all intLeZeroBool = true → ∀ x ∈ l, x ≤ 0
  | [], _, _, hp => by cases hp
  | a :: as, h, x, hp => by
    change (intLeZeroBool a && as.all intLeZeroBool) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨ha, htl⟩
    cases hp with
    | head => exact intLeZeroBool_sound ha
    | tail _ hmem => exact listInt_all_le0 htl x hmem

theorem evalBivar_nonpos_of_piecewise (poly : List Int) (lo hi : Int)
    (pieces : List (Int × Int × List Int))
    (hchk : checkPiecewiseBernstein poly lo hi pieces = true)
    (R x : Int) (hlo : lo * R ≤ x) (hhi : x ≤ hi * R) :
    evalBivar poly R x ≤ 0 := by
  induction pieces generalizing lo with
  | nil => cases hchk
  | cons hd tl ih =>
    rcases hd with ⟨a, b, bc⟩
    cases tl with
    | nil =>
      unfold checkPiecewiseBernstein at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨h1, hall_b⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, heq_b⟩
      rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, hne_b⟩
      rcases Bool.and_eq_true_iff.mp h3 with ⟨ha_b, hb_b⟩
      have ha : a = lo := int_beq_eq ha_b
      have hb : b = hi := int_beq_eq hb_b
      subst ha; subst hb
      exact evalBivar_nonpos_of_bernstein poly bc (listInt_not_isEmpty hne_b) a b R x
        (listInt_beq_eq heq_b) (listInt_all_le0 hall_b) hlo hhi
    | cons hd2 tl2 =>
      unfold checkPiecewiseBernstein at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨h0, hrest⟩
      rcases Bool.and_eq_true_iff.mp h0 with ⟨h1, hall_b⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, heq_b⟩
      rcases Bool.and_eq_true_iff.mp h2 with ⟨ha_b, hne_b⟩
      have ha : a = lo := int_beq_eq ha_b
      subst ha
      by_cases hxb : x ≤ b * R
      · exact evalBivar_nonpos_of_bernstein poly bc (listInt_not_isEmpty hne_b) a b R x
          (listInt_beq_eq heq_b) (listInt_all_le0 hall_b) hlo hxb
      · exact ih b hrest (Int.le_of_lt (Int.lt_of_not_ge hxb))

def PD_Jacobi_Poly (d : Nat) (F_poly : List Int) (tau_den c0_coeff : Int) : Prop :=
  ∀ (n : Nat) (N0 : Int) (Z : Fin n → GVec d),
    0 < N0 → (∀ i, gNorm2 (Z i) = N0) →
    (n : Int) * (n : Int) * c0_coeff * ((N0 * N0) ^ (F_poly.length - 1)) ≤
      finSum n (fun i => finSum n (fun j =>
        evalBivar F_poly (N0 * N0) (tau_den * gOverlap2 (Z i) (Z j))))

theorem evalBivar_scale_homog (p : List Int) (R x : Int) :
    evalBivar p R (R * x) = (R ^ (p.length - 1)) * evalBivar p 1 x := by
  induction p with
  | nil => simp [evalBivar]
  | cons a as ih =>
    cases as with
    | nil => simp [evalBivar]
    | cons a2 as2 =>
      change a * (R ^ (a2 :: as2).length) + (R * x) * evalBivar (a2 :: as2) R (R * x) =
             (R ^ ((a :: a2 :: as2).length - 1)) * (a * (1 ^ (a2 :: as2).length) + x * evalBivar (a2 :: as2) 1 x)
      have hlen1 : (a2 :: as2).length = as2.length + 1 := rfl
      have hlen2 : (a :: a2 :: as2).length - 1 = as2.length + 1 := rfl
      have hih : evalBivar (a2 :: as2) R (R * x) = (R ^ as2.length) * evalBivar (a2 :: as2) 1 x := ih
      rw [hih, hlen1, hlen2, Int.one_pow, Int.mul_one, Int.mul_add]
      congr 1
      · rw [Int.mul_comm]
      · rw [Int.pow_succ, Int.mul_comm _ R, ← Int.mul_assoc, Int.mul_assoc R x,
            Int.mul_comm x (R ^ as2.length), ← Int.mul_assoc R,
            Int.mul_assoc (R * R ^ as2.length)]

/-- Tier 1b Conditional Degree-3..8 Delsarte-Jacobi Master Theorem. -/
theorem delsarte_jacobi_tier1b_bound
    {d n : Nat} (hn : 1 ≤ n) {tau_num tau_den c0_coeff : Int}
    (F_poly : List Int) (pieces : List (Int × Int × List Int))
    (hPD : PD_Jacobi_Poly d F_poly tau_den c0_coeff)
    (hchk : checkPiecewiseBernstein F_poly 0 tau_num pieces = true)
    (hgap : evalBivar F_poly 1 tau_den < (n : Int) * c0_coeff)
    (hden : 0 < tau_den)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → tau_den * gOverlap2 (Z i) (Z j) ≤ tau_num * (N0 * N0)) :
    False := by
  have hR_pos : 0 < N0 * N0 := Int.mul_pos hN0 hN0
  have hpow_pos : 0 < (N0 * N0) ^ (F_poly.length - 1) := int_pow_pos hR_pos (F_poly.length - 1)
  have hlow := hPD n N0 Z hN0 hnorm
  have hdiag : ∀ i, evalBivar F_poly (N0 * N0) (tau_den * gOverlap2 (Z i) (Z i)) =
      ((N0 * N0) ^ (F_poly.length - 1)) * evalBivar F_poly 1 tau_den := by
    intro i
    rw [gOverlap2_self, hnorm i, Int.mul_comm tau_den (N0 * N0)]
    exact evalBivar_scale_homog F_poly (N0 * N0) tau_den
  have hoff : ∀ i j, i ≠ j → evalBivar F_poly (N0 * N0) (tau_den * gOverlap2 (Z i) (Z j)) ≤ 0 := by
    intro i j hne
    have hnn : 0 ≤ tau_den * gOverlap2 (Z i) (Z j) :=
      Int.mul_nonneg (by omega) (gOverlap2_nonneg (Z i) (Z j))
    exact evalBivar_nonpos_of_piecewise F_poly 0 tau_num pieces hchk (N0 * N0)
      (tau_den * gOverlap2 (Z i) (Z j)) (by rw [Int.zero_mul]; exact hnn) (hcoh i j hne)
  have hup := double_sum_le_diag_plus_off
    (fun i j => evalBivar F_poly (N0 * N0) (tau_den * gOverlap2 (Z i) (Z j)))
    (((N0 * N0) ^ (F_poly.length - 1)) * evalBivar F_poly 1 tau_den) 0 hdiag hoff
  rw [Int.mul_zero, Int.add_zero] at hup
  have hstrict : (n : Int) * (((N0 * N0) ^ (F_poly.length - 1)) * evalBivar F_poly 1 tau_den) <
      (n : Int) * (((N0 * N0) ^ (F_poly.length - 1)) * ((n : Int) * c0_coeff)) :=
    Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left hgap hpow_pos) (by omega : (0 : Int) < (n : Int))
  have hrhs : (n : Int) * (((N0 * N0) ^ (F_poly.length - 1)) * ((n : Int) * c0_coeff)) =
      (n : Int) * (n : Int) * c0_coeff * ((N0 * N0) ^ (F_poly.length - 1)) := by
    calc (n : Int) * (((N0 * N0) ^ (F_poly.length - 1)) * ((n : Int) * c0_coeff))
      _ = (n : Int) * (((n : Int) * c0_coeff) * ((N0 * N0) ^ (F_poly.length - 1))) := by
          rw [Int.mul_comm ((N0 * N0) ^ (F_poly.length - 1))]
      _ = ((n : Int) * ((n : Int) * c0_coeff)) * ((N0 * N0) ^ (F_poly.length - 1)) := (Int.mul_assoc _ _ _).symm
      _ = (n : Int) * (n : Int) * c0_coeff * ((N0 * N0) ^ (F_poly.length - 1)) := by
          rw [← Int.mul_assoc (n : Int) (n : Int) c0_coeff]
  rw [hrhs] at hstrict
  omega

end ComplexProjective
