"""Generate lean/ComplexProjectiveCerts.lean and modular Phase 3 Lean record certificates."""

from __future__ import annotations

import json
from fractions import Fraction
from math import comb, gcd, lcm
from pathlib import Path

from cp_packing.delsarte_lp import jacobi_q_coeffs_exact


def to_lean_piecewise(cert: dict) -> dict:
    """Convert a rational degree-K piecewise Bernstein Delsarte certificate to exact integers."""
    d = int(cert["d"])
    n = int(cert["n"])
    deg = int(cert["degree"])
    c_rat = [Fraction(s) for s in cert["c_rat_str"]]
    knots = [Fraction(s) for s in cert["interval_knots_str"]]
    mono = [Fraction(0)] * (deg + 1)
    for k, ck in enumerate(c_rat):
        pk = jacobi_q_coeffs_exact(d, k)
        for j, coef in enumerate(pk):
            mono[j] += ck * coef
    q_lcm = 1
    for kn in knots:
        q_lcm = lcm(q_lcm, kn.denominator)
    fu = [mono[j] / (q_lcm**j) for j in range(deg + 1)]
    pieces_rat: list[tuple[int, int, list[Fraction]]] = []
    scale_den = 1
    for i in range(len(knots) - 1):
        a = int(knots[i] * q_lcm)
        b = int(knots[i + 1] * q_lcm)
        w = b - a
        g = [Fraction(0)] * (deg + 1)
        for j in range(deg + 1):
            for m in range(j + 1):
                g[m] += fu[j] * comb(j, m) * (a ** (j - m)) * (w**m)
        bc: list[Fraction] = []
        for r in range(deg + 1):
            b_r = Fraction(0)
            for m in range(r + 1):
                b_r += g[m] * Fraction(comb(r, m), comb(deg, m))
            if b_r > 0:
                raise ValueError(f"Positive Bernstein coefficient {b_r} on ({d},{n})")
            bc_r = b_r * comb(deg, r) / (w**deg)
            scale_den = lcm(scale_den, bc_r.denominator)
            bc.append(bc_r)
        pieces_rat.append((a, b, bc))
    for fj in fu:
        scale_den = lcm(scale_den, fj.denominator)
    scale_den = lcm(scale_den, c_rat[0].denominator)
    f_int = [int(fj * scale_den) for fj in fu]
    c0_int = int(c_rat[0] * scale_den)
    pieces_int: list[tuple[int, int, list[int]]] = [
        (a, b, [int(x * scale_den) for x in bc_rat]) for a, b, bc_rat in pieces_rat
    ]
    g_all = gcd(c0_int, *(abs(x) for x in f_int))
    for _, _, bc_int in pieces_int:
        for x in bc_int:
            g_all = gcd(g_all, abs(x))
    f_int = [x // g_all for x in f_int]
    c0_int //= g_all
    pieces_int = [(a, b, [x // g_all for x in bc_int]) for a, b, bc_int in pieces_int]
    f_at_1 = sum(f_int[j] * (q_lcm**j) for j in range(deg + 1))
    if not (f_at_1 < n * c0_int):
        raise ValueError(f"Gap failed for ({d},{n}): {f_at_1} >= {n * c0_int}")
    return {
        "d": d,
        "n": n,
        "tau_num": int(knots[-1] * q_lcm),
        "tau_den": q_lcm,
        "c0": c0_int,
        "F_poly": f_int,
        "pieces": pieces_int,
        "mu_lb": float(cert["mu_lb"]),
        "gos_lb": float(cert["gos_table_lb"]),
    }


def _fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(f"({x} : Int)" if x < 0 else str(x) for x in xs) + "]"


HEADER = r'''import ComplexProjective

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

private theorem neg_sub (x y : RingRS) : neg (sub x y) = sub y x := by
  apply ext <;> dsimp [neg, sub] <;> omega

private theorem sub_neg_right (x y : RingRS) : sub x (neg y) = add x y := by
  apply ext <;> dsimp [sub, neg, add] <;> omega

private theorem sub_neg_left (x y : RingRS) : sub (neg x) y = neg (add x y) := by
  apply ext <;> dsimp [sub, neg, add] <;> omega

private theorem add_neg_right (x y : RingRS) : add x (neg y) = sub x y := by
  apply ext <;> dsimp [add, neg, sub] <;> omega

private theorem add_neg_left (x y : RingRS) : add (neg x) y = sub y x := by
  apply ext <;> dsimp [add, neg, sub] <;> omega

private theorem mul_neg_left (x y : RingRS) : mul (neg x) y = neg (mul x y) := by
  apply ext <;> simp only [mul, neg, Int.neg_mul, Int.mul_neg] <;> omega

private theorem mul_neg_right (x y : RingRS) : mul x (neg y) = neg (mul x y) := by
  apply ext <;> simp only [mul, neg, Int.mul_neg] <;> omega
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

'''


def generate_certs_lean(repo_root: Path) -> Path:
    delsarte_path = repo_root / "artifacts" / "delsarte" / "delsarte_deg8_certs.json"
    delsarte_data = json.loads(delsarte_path.read_text(encoding="utf-8"))
    by_pair = {(int(r["d"]), int(r["n"])): r for r in delsarte_data["certified_cells"]}

    target_pairs = [(3, 14), (3, 21), (3, 39), (4, 41), (4, 49)]
    delsarte_blocks: list[str] = []
    for d, n in target_pairs:
        c = to_lean_piecewise(by_pair[(d, n)])
        pieces_str = ",\n    ".join(
            f"({a}, {b}, {_fmt_int_list(bc)})" for a, b, bc in c["pieces"]
        )
        block = f"""/-- Tier 1b Degree-8 Delsarte-Jacobi Certificate for `(d={d}, n={n})`:
    proves `mu^2 > {c['tau_num']}/{c['tau_den']}` (`mu > {c['mu_lb']:.6f}`, strictly sharpening
    GameofSloanes lower bound `{c['gos_lb']:.6f}`) conditional on `PD_Jacobi_Poly`. -/
def delsarteF_{d}_{n} : List Int :=
  {_fmt_int_list(c['F_poly'])}

def delsartePieces_{d}_{n} : List (Int × Int × List Int) :=
  [
    {pieces_str}
  ]

theorem delsarte_tier1b_{d}_{n}
    (hPD : PD_Jacobi_Poly {d} delsarteF_{d}_{n} {c['tau_den']} {c['c0']})
    {{N0 : Int}} (hN0 : 0 < N0) (Z : Fin {n} → GVec {d})
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → ({c['tau_den']} : Int) * gOverlap2 (Z i) (Z j) ≤ ({c['tau_num']} : Int) * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound (by omega : 1 ≤ {n}) delsarteF_{d}_{n} delsartePieces_{d}_{n}
    hPD (by decide) (by decide) (by decide) hN0 Z hnorm hcoh
"""
        delsarte_blocks.append(block)

    out_path = repo_root / "lean" / "ComplexProjectiveCerts.lean"
    content = HEADER + "\n".join(delsarte_blocks) + "\nend ComplexProjectiveCerts\n"
    out_path.write_text(content, encoding="utf-8", newline="\n")
    return out_path


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out = generate_certs_lean(root)
    print(f"Generated {out} ({out.stat().st_size} bytes)")
