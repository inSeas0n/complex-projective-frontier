import ComplexProjectiveUmbrella

/-!
# The Theorems of Complex-Projective-Frontier, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.36.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` or `Iff.rfl` how every core definition and
  predicate used by the main theorems unfolds into primitive Lean `Init` types
  (`Int`, `Nat`, `Bool`, `Fin`, `List`).
- Each theorem `example` restates all 70 headline theorems across all 20 production modules
  (Tier 1a universal harmonic-tensor bounds, Tier 1b Degree-3..8 Delsarte-Jacobi master theorem
  and 5 flagship Degree-8 certificates, 7 classical designs, 4 exact algebraic discoveries,
  7 exact BigInt GameofSloanes record certificates, and 7 exact `10^-20` PSLQ minimal-polynomial
  IVT root-isolation certificates) with their full unabbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem depends strictly on a
  subset of `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open ComplexProjective
open ComplexProjectiveCerts

namespace ComplexProjective.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (a : GInt) : a.norm2 = a.re * a.re + a.im * a.im := rfl

example {d : Nat} (u v : GVec d) :
    gDot u v = GInt.gFinSum d (fun r => (u r).conj * v r) := rfl

example {d : Nat} (u : GVec d) :
    gNorm2 u = finSum d (fun r => (u r).norm2) := rfl

example {d : Nat} (u v : GVec d) :
    gOverlap2 u v = (gDot u v).norm2 := rfl

example {d : Nat} (u : GVec d) (r s : Fin d) :
    projEntry u r s = u r * (u s).conj := rfl

example (d R T : Int) :
    C1 d R T = d * T - R := rfl

example {d : Nat} (N0 : Int) (u : GVec d) (r s : Fin d) :
    XEntry N0 u r s =
      GInt.scale (d : Int) (projEntry u r s) - (if r = s then GInt.ofInt N0 else GInt.zero) := rfl

example (d R T : Int) :
    C2 d R T = (d + 1) * (d + 2) * (T * T) - 4 * (d + 1) * T * R + 2 * (R * R) := rfl

example {d : Nat} (a b : Fin d) :
    kDelta a b = if a = b then 1 else 0 := rfl

example {d : Nat} (u : GVec d) (a b c e : Fin d) :
    S2Entry u a b c e =
      GInt.scale (kDelta b e) (projEntry u a c)
      + GInt.scale (kDelta b c) (projEntry u a e)
      + GInt.scale (kDelta a e) (projEntry u b c)
      + GInt.scale (kDelta a c) (projEntry u b e) := rfl

example {d : Nat} (N0 : Int) (u : GVec d) (a b c e : Fin d) :
    KEntry N0 u a b c e =
      GInt.scale (((d : Int) + 1) * ((d : Int) + 2)) (projEntry u a c * projEntry u b e)
      - GInt.scale (((d : Int) + 1) * N0) (S2Entry u a b c e)
      + GInt.ofInt ((N0 * N0) * (kDelta a c * kDelta b e + kDelta a e * kDelta b c)) := rfl

example (bCoeffs : List Int) (u v : Int) :
    evalBernstein bCoeffs u v =
      (bCoeffs.zipIdx).foldl (fun acc (bj, j) => acc + bj * (u ^ j) * (v ^ (bCoeffs.length - 1 - j))) 0 := rfl

example (a : Int) (as : List Int) (R T : Int) :
    evalBivar (a :: as) R T = a * (R ^ as.length) + T * evalBivar as R T := rfl

example (d : Nat) (F_poly : List Int) (tau_den c0_coeff : Int) :
    PD_Jacobi_Poly d F_poly tau_den c0_coeff ↔
      ∀ (n : Nat) (N0 : Int) (Z : Fin n → GVec d),
        0 < N0 → (∀ i, gNorm2 (Z i) = N0) →
        (n : Int) * (n : Int) * c0_coeff * ((N0 * N0) ^ (F_poly.length - 1)) ≤
          finSum n (fun i => finSum n (fun j =>
            evalBivar F_poly (N0 * N0) (tau_den * gOverlap2 (Z i) (Z j)))) :=
  Iff.rfl

/-! ## Theorem Family 1: Tier 1a Universal Harmonic-Tensor Bounds & Non-Tightness (`ComplexProjective`) -/

example {d n : Nat} (hd : 2 ≤ d) (hn : 1 ≤ n) {N0 Tmax : Int}
    (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    ((n : Int) - (d : Int)) * (N0 * N0) ≤ (d : Int) * ((n : Int) - 1) * Tmax :=
  complex_welch_bound hd hn Z hnorm hcoh

example :
    ∀ (m : Nat) (v : Fin (m + 1) → Fin m → Int),
      ∃ α : Fin (m + 1) → Int,
        (∃ i, α i ≠ 0) ∧ (∀ c : Fin m, finSum (m + 1) (fun i => α i * v i c) = 0) :=
  exists_nontrivial_lin_dep

example {d n : Nat} (hd : 2 ≤ d) (hn : d * d < n) {N0 Tmax : Int}
    (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    N0 * N0 ≤ (d : Int) * Tmax :=
  complex_orthoplex_bound hd hn Z hnorm hcoh

example {d n : Nat} (hd : 2 ≤ d) (hn : d < n) {N0 Tmax : Int}
    (hN0 : 0 < N0) (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → gOverlap2 (Z i) (Z j) ≤ Tmax) :
    (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (N0 * N0) ≤
    ((d : Int) + 1) * ((n : Int) - (d : Int)) * Tmax :=
  complex_levenshtein2_bound hd hn hN0 Z hnorm hcoh

example (D wi wj m2_orig m2_comp : Int)
    (hrel : (D - wi) * (D - wj) * m2_comp = wi * wj * m2_orig)
    (heq_w : wi = wj) (hpos : 0 < D - wi) (hw_half : 2 * wi = D) :
    m2_comp = m2_orig :=
  weighted_naimark_coherence_ratio D wi wj m2_orig m2_comp hrel heq_w hpos hw_half

example :
    (21 + 3 * 5) * 28 = 3 * (16 * 21) ∧
    (3 * 3) * 28 = 3 * (4 * 21) ∧
    6 * 3 + 3 * 4 + 6 * 2 = 42 ∧
    (6 * (7 - 3) - (4 + 4) * 3 = 0 ∧ 4 * 3 + 4 * (-3) = 0) ∧
    ((-13 : Int) * 1 - 8 = -21 ∧ 21 * 56 = 3 * 392) ∧
    (∀ s21 : Int, 0 < s21 → 3 * s21 - 6 < 3 * s21 ∧ 3 * s21 < 3 * s21 + 6) :=
  witness_4_6_exact_kkt_and_nontight

example (s13 : Int) (hs13 : s13 * s13 = 13) :
    2 * (2 + s13) + 2 * (7 - s13) = 18 ∧
    (s13 - 1) * (s13 - 1) = 2 * (7 - s13) ∧
    3 * (2 * s13) + 6 * (13 - s13) = 78 ∧
    (2 * s13) * (3 * (s13 - 1) - (7 - s13)) = (13 - s13) * (7 - s13) ∧
    (2 * s13) * (-(3 * (s13 - 1)) - 2 * (7 - s13)) + (13 - s13) * (18 - 2 * (7 - s13)) = 0 ∧
    2 + s13 ≠ 5 :=
  witness_3_5_exact_kkt_and_nontight s13 hs13

/-! ## Theorem Family 2: Tier 1b Degree-3..8 Delsarte-Jacobi Master Theorem (`ComplexProjective`) -/

example (poly : List Int) (lo hi : Int)
    (pieces : List (Int × Int × List Int))
    (hchk : checkPiecewiseBernstein poly lo hi pieces = true)
    (R x : Int) (hlo : lo * R ≤ x) (hhi : x ≤ hi * R) :
    evalBivar poly R x ≤ 0 :=
  evalBivar_nonpos_of_piecewise poly lo hi pieces hchk R x hlo hhi

example {d n : Nat} (hn : 1 ≤ n) {tau_num tau_den c0_coeff : Int}
    (F_poly : List Int) (pieces : List (Int × Int × List Int))
    (hPD : PD_Jacobi_Poly d F_poly tau_den c0_coeff)
    (hchk : checkPiecewiseBernstein F_poly 0 tau_num pieces = true)
    (hgap : evalBivar F_poly 1 tau_den < (n : Int) * c0_coeff)
    (hden : 0 < tau_den)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin n → GVec d)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → tau_den * gOverlap2 (Z i) (Z j) ≤ tau_num * (N0 * N0)) :
    False :=
  delsarte_jacobi_tier1b_bound hn F_poly pieces hPD hchk hgap hden hN0 Z hnorm hcoh

/-! ## Theorem Family 3: Tier 1a Classical Designs (`ComplexProjectiveCerts`) -/

example :
    (∀ p : Fin 64, gNorm2 (hoggar64 p) = 6) ∧
    (∀ p q : Fin 64, p ≠ q → gOverlap2 (hoggar64 p) (hoggar64 q) = 4) ∧
    ((64 : Int) - 8) * (6 * 6) = 8 * ((64 : Int) - 1) * 4 :=
  hoggar64_sic_povm

example :
    (∀ i : Fin 20, gNorm2 (mub4_20 i) = 4) ∧
    (∀ i j : Fin 20, i ≠ j → gOverlap2 (mub4_20 i) (mub4_20 j) ≤ 4) ∧
    (∀ i j : Fin 20, i.val / 4 = j.val / 4 → i ≠ j → gOverlap2 (mub4_20 i) (mub4_20 j) = 0) ∧
    (∀ i j : Fin 20, i.val / 4 ≠ j.val / 4 → gOverlap2 (mub4_20 i) (mub4_20 j) = 4) :=
  mub_4_20_orthoplex_sharp

example :
    (∀ i : Fin 9, eNorm2_3 (hesse3_9 i) = 2) ∧
    (∀ i j : Fin 9, i ≠ j → eOverlap2_3 (hesse3_9 i) (hesse3_9 j) = 1) ∧
    ((9 : Int) - 3) * (2 * 2) = 3 * ((9 : Int) - 1) * 1 :=
  hesse_3_9_sic_povm

example :
    (∀ i : Fin 12, 0 < eNorm2_3 (mub3_12 i)) ∧
    (∀ i j : Fin 12, i ≠ j → 3 * eOverlap2_3 (mub3_12 i) (mub3_12 j) ≤ eNorm2_3 (mub3_12 i) * eNorm2_3 (mub3_12 j)) ∧
    (∀ i j : Fin 12, i.val / 3 = j.val / 3 → i ≠ j → eOverlap2_3 (mub3_12 i) (mub3_12 j) = 0) ∧
    (∀ i j : Fin 12, i.val / 3 ≠ j.val / 3 →
      3 * eOverlap2_3 (mub3_12 i) (mub3_12 j) = eNorm2_3 (mub3_12 i) * eNorm2_3 (mub3_12 j)) :=
  mub_3_12_orthoplex_sharp

example :
    (∀ i : Fin 6, phiInner3 (etf3_6 i) (etf3_6 i) = ⟨2, 1⟩) ∧
    (∀ i j : Fin 6, i ≠ j →
      PhiInt.scale 5 (PhiInt.mul (phiInner3 (etf3_6 i) (etf3_6 j)) (phiInner3 (etf3_6 i) (etf3_6 j))) =
      PhiInt.mul ⟨2, 1⟩ ⟨2, 1⟩) ∧
    ((6 : Int) - 3) * 5 = 3 * ((6 : Int) - 1) * 1 :=
  etf_3_6_welch_sharp

example :
    (∀ i : Fin 7, z7Inner4 (etf4_7 i) (etf4_7 i) = ⟨4, 0, 0, 0, 0, 0⟩) ∧
    (∀ i j : Fin 7, i ≠ j →
      Zeta7.mul (z7Inner4 (etf4_7 i) (etf4_7 j)) (z7Inner4 (etf4_7 i) (etf4_7 j)).conj =
      ⟨2, 0, 0, 0, 0, 0⟩) ∧
    ((7 : Int) - 4) * 16 = 4 * ((7 : Int) - 1) * 2 :=
  etf_4_7_welch_sharp

example :
    (∀ i : Fin 16, rscInner4 (zauner4_16 i) (zauner4_16 i) = ⟨zaunerN0, RingRS.zero⟩) ∧
    (∀ i j : Fin 16, i ≠ j →
      RingRS.scale 5 (rscInner4 (zauner4_16 i) (zauner4_16 j)).norm2 = RingRS.mul zaunerN0 zaunerN0) ∧
    ((16 : Int) - 4) * 5 = 4 * ((16 : Int) - 1) * 1 :=
  zauner_4_16_sic_povm

/-! ## Theorem Family 4: Flagship Tier 1b Degree-8 Delsarte-Jacobi Lower Bounds (`ComplexProjectiveCerts`) -/

example
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_14 12800000 1683882640698884395750772742848562464873418056495720907338257929510007603200000000000000000)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 14 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (4662912 : Int) * (N0 * N0)) :
    False :=
  delsarte_tier1b_3_14 hPD hN0 Z hnorm hcoh

example
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_21 320000 491838238029798768223335811392038672981087141852871261264455440255547166687232)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 21 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (320000 : Int) * gOverlap2 (Z i) (Z j) ≤ (142208 : Int) * (N0 * N0)) :
    False :=
  delsarte_tier1b_3_21 hPD hN0 Z hnorm hcoh

example
    (hPD : PD_Jacobi_Poly 3 delsarteF_3_39 12800000 116838769529770888610973016130502629079796395390406574997261718301761601924170213432286439430400839333774968615862272)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 39 → GVec 3)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (7216512 : Int) * (N0 * N0)) :
    False :=
  delsarte_tier1b_3_39 hPD hN0 Z hnorm hcoh

example
    (hPD : PD_Jacobi_Poly 4 delsarteF_4_41 12800000 10047594413961192221003880853409327468064111804769049082326770818461878506397630464)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 41 → GVec 4)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (12800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (4336256 : Int) * (N0 * N0)) :
    False :=
  delsarte_tier1b_4_41 hPD hN0 Z hnorm hcoh

example
    (hPD : PD_Jacobi_Poly 4 delsarteF_4_49 800000 5520862845148398089345433681094966979363075438696414034418364055552)
    {N0 : Int} (hN0 : 0 < N0) (Z : Fin 49 → GVec 4)
    (hnorm : ∀ i, gNorm2 (Z i) = N0)
    (hcoh : ∀ i j, i ≠ j → (800000 : Int) * gOverlap2 (Z i) (Z j) ≤ (300672 : Int) * (N0 * N0)) :
    False :=
  delsarte_tier1b_4_49 hPD hN0 Z hnorm hcoh

/-! ## Theorem Family 5: Exact Algebraic Discovery Certificates (`certs.Cert_Exact_*`) -/

example :
    Cert_Exact_6x48_Zeta42.Z42.add
      (Cert_Exact_6x48_Zeta42.Z42.sub
        (Cert_Exact_6x48_Zeta42.Z42.mul Cert_Exact_6x48_Zeta42.Z42.z6 Cert_Exact_6x48_Zeta42.Z42.z6)
        Cert_Exact_6x48_Zeta42.Z42.z6)
      Cert_Exact_6x48_Zeta42.Z42.one = Cert_Exact_6x48_Zeta42.Z42.zero ∧
    Cert_Exact_6x48_Zeta42.Z42.add
      (Cert_Exact_6x48_Zeta42.Z42.add
        (Cert_Exact_6x48_Zeta42.Z42.add
          (Cert_Exact_6x48_Zeta42.Z42.add
            (Cert_Exact_6x48_Zeta42.Z42.add
              (Cert_Exact_6x48_Zeta42.Z42.add
                (Cert_Exact_6x48_Zeta42.Z42.pow 0 0) (Cert_Exact_6x48_Zeta42.Z42.pow 1 0))
              (Cert_Exact_6x48_Zeta42.Z42.pow 2 0))
            (Cert_Exact_6x48_Zeta42.Z42.pow 3 0))
          (Cert_Exact_6x48_Zeta42.Z42.pow 4 0))
        (Cert_Exact_6x48_Zeta42.Z42.pow 5 0))
      (Cert_Exact_6x48_Zeta42.Z42.pow 6 0) = Cert_Exact_6x48_Zeta42.Z42.zero ∧
    Cert_Exact_6x48_Zeta42.Z42.mul Cert_Exact_6x48_Zeta42.Z42.z6 (Cert_Exact_6x48_Zeta42.Z42.conj Cert_Exact_6x48_Zeta42.Z42.z6) =
      Cert_Exact_6x48_Zeta42.Z42.one ∧
    Cert_Exact_6x48_Zeta42.Z42.mul Cert_Exact_6x48_Zeta42.Z42.z7 (Cert_Exact_6x48_Zeta42.Z42.conj Cert_Exact_6x48_Zeta42.Z42.z7) =
      Cert_Exact_6x48_Zeta42.Z42.one :=
  Cert_Exact_6x48_Zeta42.Z42.cyclotomic_relations_hold

example :
    ∀ (dt : Fin 7) (dc : Fin 6),
      Cert_Exact_6x48_Zeta42.Z42.normSq (Cert_Exact_6x48_Zeta42.gaussSum dt.val dc.val) =
        Cert_Exact_6x48_Zeta42.Z42.ofInt (Cert_Exact_6x48_Zeta42.gaussSumNormInt dt.val dc.val) :=
  Cert_Exact_6x48_Zeta42.gaussSum_exact_spectrum

example (i : Fin 48) :
    Cert_Exact_6x48_Zeta42.inner48 i i = Cert_Exact_6x48_Zeta42.Z42.ofInt (Cert_Exact_6x48_Zeta42.norm48Val i) ∧
    0 < Cert_Exact_6x48_Zeta42.norm48Val i :=
  Cert_Exact_6x48_Zeta42.vec48_exact_norms i

example (i j : Fin 48) (hlt : i.val < j.val) :
    ∃ m : Int,
      Cert_Exact_6x48_Zeta42.Z42.normSq (Cert_Exact_6x48_Zeta42.inner48 i j) = Cert_Exact_6x48_Zeta42.Z42.ofInt m ∧
      36 * m ≤ 7 * (Cert_Exact_6x48_Zeta42.norm48Val i * Cert_Exact_6x48_Zeta42.norm48Val j) :=
  Cert_Exact_6x48_Zeta42.gauss_sum_6x48_exact_coherence i j hlt

example :
    ∀ r c : Fin 6,
      Cert_Exact_6x48_Zeta42.frameOp6x48 r c =
        if r = c then Cert_Exact_6x48_Zeta42.Z42.ofInt 48 else Cert_Exact_6x48_Zeta42.Z42.zero :=
  Cert_Exact_6x48_Zeta42.gauss_sum_6x48_is_tight_frame

example :
    7 * (100000000 : Int) ^ 2 < 36 * (44190326 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (44643020 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45132430 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45560317 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (45924802 : Int) ^ 2 ∧
    7 * (100000000 : Int) ^ 2 < 36 * (46253866 : Int) ^ 2 :=
  Cert_Exact_6x48_Zeta42.gauss_sum_6x48_beats_all_six_live_gos_records

example :
    let s : Cert_Exact_3x15_Tight.R17 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
    let q : Cert_Exact_3x15_Tight.R17 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    let a : Cert_Exact_3x15_Tight.R17 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    Cert_Exact_3x15_Tight.R17.mul s s = Cert_Exact_3x15_Tight.R17.ofInt 17 ∧
    Cert_Exact_3x15_Tight.R17.mul q q = Cert_Exact_3x15_Tight.R17.ofInt 2 ∧
    Cert_Exact_3x15_Tight.R17.mul a a = Cert_Exact_3x15_Tight.R17.ofQ17 7 (-1) :=
  Cert_Exact_3x15_Tight.ring_relations_hold

example :
    ∀ i : Fin 15, Cert_Exact_3x15_Tight.inner15 i i = Cert_Exact_3x15_Tight.C17.ofInt 4096 :=
  Cert_Exact_3x15_Tight.vec15_exact_norms

example :
    ∀ i j : Fin 15, i.val < j.val → Cert_Exact_3x15_Tight.pairOverlapLeMuSq i j = true :=
  Cert_Exact_3x15_Tight.exact_3x15_coherence_bound

example :
    ∀ i j : Fin 15, i.val < j.val → Cert_Exact_3x15_Tight.pairInFourSpectrum i j = true :=
  Cert_Exact_3x15_Tight.exact_3x15_four_value_spectrum

example :
    ∀ r c : Fin 3,
      Cert_Exact_3x15_Tight.frameOp15 r c =
        if r = c then Cert_Exact_3x15_Tight.C17.ofInt 20480 else Cert_Exact_3x15_Tight.C17.zero :=
  Cert_Exact_3x15_Tight.exact_3x15_is_tight_frame

example :
    let t := Cert_Exact_3x15_Tight.R17.ofQ17 9 1
    let t2 := Cert_Exact_3x15_Tight.R17.mul t t
    let lhs := Cert_Exact_3x15_Tight.R17.add
      (Cert_Exact_3x15_Tight.R17.sub
        (Cert_Exact_3x15_Tight.R17.mul (Cert_Exact_3x15_Tight.R17.ofInt 16) t2)
        (Cert_Exact_3x15_Tight.R17.mul (Cert_Exact_3x15_Tight.R17.ofInt 288) t))
      (Cert_Exact_3x15_Tight.R17.ofInt 1024)
    lhs = Cert_Exact_3x15_Tight.R17.zero :=
  Cert_Exact_3x15_Tight.exact_3x15_minpoly_identity

example :
    let t := Cert_Exact_4x9_Algebraic.Z29.mk 7 (-1)
    Cert_Exact_4x9_Algebraic.Z29.add
      (Cert_Exact_4x9_Algebraic.Z29.sub
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 5) (Cert_Exact_4x9_Algebraic.Z29.mul t t))
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 70) t))
      (Cert_Exact_4x9_Algebraic.Z29.ofInt 100) = Cert_Exact_4x9_Algebraic.Z29.zero :=
  Cert_Exact_4x9_Algebraic.exact_4x9_minpoly

example :
    Cert_Exact_4x9_Algebraic.Z29.add
      (Cert_Exact_4x9_Algebraic.Z29.add Cert_Exact_4x9_Algebraic.c0sq210 Cert_Exact_4x9_Algebraic.c2sq210)
      Cert_Exact_4x9_Algebraic.c13sum210 = Cert_Exact_4x9_Algebraic.Z29.ofInt 210 ∧
    Cert_Exact_4x9_Algebraic.Z29.sub
      (Cert_Exact_4x9_Algebraic.Z29.sub Cert_Exact_4x9_Algebraic.c0sq210 Cert_Exact_4x9_Algebraic.c2sq210)
      Cert_Exact_4x9_Algebraic.c13sum210 = Cert_Exact_4x9_Algebraic.g01_210 ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos
      (Cert_Exact_4x9_Algebraic.Z29.sub
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 210) Cert_Exact_4x9_Algebraic.t210)
        (Cert_Exact_4x9_Algebraic.Z29.mul Cert_Exact_4x9_Algebraic.g01_210 Cert_Exact_4x9_Algebraic.g01_210)) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.sub
      (Cert_Exact_4x9_Algebraic.Z29.add
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 2) Cert_Exact_4x9_Algebraic.c0sq210)
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 2) Cert_Exact_4x9_Algebraic.c2sq210))
      Cert_Exact_4x9_Algebraic.c13sum210 =
      Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 2) Cert_Exact_4x9_Algebraic.c0sq210 ∧
    Cert_Exact_4x9_Algebraic.Z29.add
      (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 735)
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.mk (-1) 1) (Cert_Exact_4x9_Algebraic.Z29.mk (-1) 1)))
      (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 588) (Cert_Exact_4x9_Algebraic.Z29.mk 134 (-22))) =
      Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 14406) (Cert_Exact_4x9_Algebraic.Z29.mk 7 (-1)) :=
  Cert_Exact_4x9_Algebraic.exact_4x9_orbit6_identities

example :
    let exactProdNum := Cert_Exact_4x9_Algebraic.Z29.mk (-72) 16
    Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 2)
      (Cert_Exact_4x9_Algebraic.Z29.mul exactProdNum exactProdNum) =
      Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 16)
        (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.mk 134 (-22)) (Cert_Exact_4x9_Algebraic.Z29.mk 7 (-1))) ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos exactProdNum = true ∧
    Cert_Exact_4x9_Algebraic.Z29.sub
      (Cert_Exact_4x9_Algebraic.Z29.add (Cert_Exact_4x9_Algebraic.Z29.mk 150 (-10)) (Cert_Exact_4x9_Algebraic.Z29.mk 75 (-5)))
      (Cert_Exact_4x9_Algebraic.Z29.mk (-216) 48) =
      Cert_Exact_4x9_Algebraic.Z29.mk 441 (-63) :=
  Cert_Exact_4x9_Algebraic.exact_4x9_cross_orbit_square_and_sum

example :
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk (-1) 1) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk 15 (-1)) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk (-169) 57) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk (-11) 3) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk 183 (-29)) = true ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk 3404 (-632)) = true ∧
    (let b := Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 225) (Cert_Exact_4x9_Algebraic.Z29.mk 15 (-1))
     let s := Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 90) (Cert_Exact_4x9_Algebraic.Z29.mk 183 (-29))
     let p := Cert_Exact_4x9_Algebraic.Z29.mk 487 (-81)
     let term1 := Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 4)
       (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.mul b b) p)
     let term2 := Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 2)
       (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.mul b p) s)
     let term3 := Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.mul b b)
       (Cert_Exact_4x9_Algebraic.Z29.mul s s)
     let lhs4 := Cert_Exact_4x9_Algebraic.Z29.sub
       (Cert_Exact_4x9_Algebraic.Z29.add
         (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 28350)
           (Cert_Exact_4x9_Algebraic.Z29.add term1 term2))
         Cert_Exact_4x9_Algebraic.Z29.zero)
       (Cert_Exact_4x9_Algebraic.Z29.add term3
         (Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt (28350 * 28350))
           (Cert_Exact_4x9_Algebraic.Z29.mul p p)))
     lhs4 = Cert_Exact_4x9_Algebraic.Z29.mul (Cert_Exact_4x9_Algebraic.Z29.ofInt 295245000)
       (Cert_Exact_4x9_Algebraic.Z29.mk (-18194499) 3386587)) ∧
    Cert_Exact_4x9_Algebraic.Z29.isPos (Cert_Exact_4x9_Algebraic.Z29.mk (-18194499) 3386587) = true :=
  Cert_Exact_4x9_Algebraic.exact_4x9_heron_triangle_feasibility

example (L : Int) :
    let u := L * L - 6 * L + 27
    81 * u * u * u - 56 * 99 * u * u + 13 * 99 * 99 * u - 99 * 99 * 99 =
      9 * (3 * L * L * L - 11 * L * L + 6 * L - 9) *
          (3 * L * L * L - 43 * L * L + 198 * L - 279) :=
  Cert_Exact_4x12_Cubic.exact_4x12_cubic_frame_potential_identity L

example :
    Cert_Exact_4x12_Cubic.evalHomogLam 333672798773728648687 Cert_Exact_4x12_Cubic.scaleD *
      Cert_Exact_4x12_Cubic.evalHomogLam 333672798773728648689 Cert_Exact_4x12_Cubic.scaleD < 0 ∧
    Cert_Exact_4x12_Cubic.evalHomogMuSq 18296349230025860765 Cert_Exact_4x12_Cubic.scaleD *
      Cert_Exact_4x12_Cubic.evalHomogMuSq 18296349230025860767 Cert_Exact_4x12_Cubic.scaleD < 0 :=
  Cert_Exact_4x12_Cubic.exact_4x12_dual_root_isolation_1e20

example : ∀ i : Fin 12, 0 < gNorm2 (Cert_Exact_4x12_Cubic.witness i) :=
  Cert_Exact_4x12_Cubic.witness_all_nonzero

example :
    ∀ i j : Fin 12, i.val < j.val →
      Cert_Exact_4x12_Cubic.exactDen * gOverlap2 (Cert_Exact_4x12_Cubic.witness i) (Cert_Exact_4x12_Cubic.witness j) ≤
      Cert_Exact_4x12_Cubic.exactNum * (gNorm2 (Cert_Exact_4x12_Cubic.witness i) * gNorm2 (Cert_Exact_4x12_Cubic.witness j)) :=
  Cert_Exact_4x12_Cubic.witness_coherence_cert

example :
    Cert_Exact_4x12_Cubic.exactNum * Cert_Exact_4x12_Cubic.scaleD ≤
      (18296349230025860767 + 10000000000000) * Cert_Exact_4x12_Cubic.exactDen :=
  Cert_Exact_4x12_Cubic.witness_agrees_with_cubic_root_1e7

/-! ## Theorem Family 6: Exact BigInt GameofSloanes Record Certificates (`certs.Cert_GoS_*`) -/

example : ∀ i : Fin 22, 0 < gNorm2 (Cert_GoS_3x22.witness i) := Cert_GoS_3x22.witness_all_nonzero
example :
    ∀ i j : Fin 22, i.val < j.val →
      Cert_GoS_3x22.exactDen * gOverlap2 (Cert_GoS_3x22.witness i) (Cert_GoS_3x22.witness j) ≤
      Cert_GoS_3x22.exactNum * (gNorm2 (Cert_GoS_3x22.witness i) * gNorm2 (Cert_GoS_3x22.witness j)) :=
  Cert_GoS_3x22.witness_coherence_cert
example : Cert_GoS_3x22.exactNum * Cert_GoS_3x22.gosTableMuSqDen < Cert_GoS_3x22.gosTableMuSqNum * Cert_GoS_3x22.exactDen :=
  Cert_GoS_3x22.witness_strictly_beats_gos_table

example : ∀ i : Fin 11, 0 < gNorm2 (Cert_GoS_4x11.witness i) := Cert_GoS_4x11.witness_all_nonzero
example :
    ∀ i j : Fin 11, i.val < j.val →
      Cert_GoS_4x11.exactDen * gOverlap2 (Cert_GoS_4x11.witness i) (Cert_GoS_4x11.witness j) ≤
      Cert_GoS_4x11.exactNum * (gNorm2 (Cert_GoS_4x11.witness i) * gNorm2 (Cert_GoS_4x11.witness j)) :=
  Cert_GoS_4x11.witness_coherence_cert
example : Cert_GoS_4x11.exactNum * Cert_GoS_4x11.gosTableMuSqDen < Cert_GoS_4x11.gosTableMuSqNum * Cert_GoS_4x11.exactDen :=
  Cert_GoS_4x11.witness_strictly_beats_gos_table

example : ∀ i : Fin 22, 0 < gNorm2 (Cert_GoS_4x22.witness i) := Cert_GoS_4x22.witness_all_nonzero
example :
    ∀ i j : Fin 22, i.val < j.val →
      Cert_GoS_4x22.exactDen * gOverlap2 (Cert_GoS_4x22.witness i) (Cert_GoS_4x22.witness j) ≤
      Cert_GoS_4x22.exactNum * (gNorm2 (Cert_GoS_4x22.witness i) * gNorm2 (Cert_GoS_4x22.witness j)) :=
  Cert_GoS_4x22.witness_coherence_cert
example : Cert_GoS_4x22.exactNum * Cert_GoS_4x22.gosTableMuSqDen < Cert_GoS_4x22.gosTableMuSqNum * Cert_GoS_4x22.exactDen :=
  Cert_GoS_4x22.witness_strictly_beats_gos_table

example : ∀ i : Fin 15, 0 < gNorm2 (Cert_GoS_6x15.witness i) := Cert_GoS_6x15.witness_all_nonzero
example :
    ∀ i j : Fin 15, i.val < j.val →
      Cert_GoS_6x15.exactDen * gOverlap2 (Cert_GoS_6x15.witness i) (Cert_GoS_6x15.witness j) ≤
      Cert_GoS_6x15.exactNum * (gNorm2 (Cert_GoS_6x15.witness i) * gNorm2 (Cert_GoS_6x15.witness j)) :=
  Cert_GoS_6x15.witness_coherence_cert
example : Cert_GoS_6x15.exactNum * Cert_GoS_6x15.gosTableMuSqDen < Cert_GoS_6x15.gosTableMuSqNum * Cert_GoS_6x15.exactDen :=
  Cert_GoS_6x15.witness_strictly_beats_gos_table

example : ∀ i : Fin 19, 0 < gNorm2 (Cert_GoS_6x19.witness i) := Cert_GoS_6x19.witness_all_nonzero
example :
    ∀ i j : Fin 19, i.val < j.val →
      Cert_GoS_6x19.exactDen * gOverlap2 (Cert_GoS_6x19.witness i) (Cert_GoS_6x19.witness j) ≤
      Cert_GoS_6x19.exactNum * (gNorm2 (Cert_GoS_6x19.witness i) * gNorm2 (Cert_GoS_6x19.witness j)) :=
  Cert_GoS_6x19.witness_coherence_cert
example : Cert_GoS_6x19.exactNum * Cert_GoS_6x19.gosTableMuSqDen < Cert_GoS_6x19.gosTableMuSqNum * Cert_GoS_6x19.exactDen :=
  Cert_GoS_6x19.witness_strictly_beats_gos_table

example : ∀ i : Fin 20, 0 < gNorm2 (Cert_GoS_6x20.witness i) := Cert_GoS_6x20.witness_all_nonzero
example :
    ∀ i j : Fin 20, i.val < j.val →
      Cert_GoS_6x20.exactDen * gOverlap2 (Cert_GoS_6x20.witness i) (Cert_GoS_6x20.witness j) ≤
      Cert_GoS_6x20.exactNum * (gNorm2 (Cert_GoS_6x20.witness i) * gNorm2 (Cert_GoS_6x20.witness j)) :=
  Cert_GoS_6x20.witness_coherence_cert
example : Cert_GoS_6x20.exactNum * Cert_GoS_6x20.gosTableMuSqDen < Cert_GoS_6x20.gosTableMuSqNum * Cert_GoS_6x20.exactDen :=
  Cert_GoS_6x20.witness_strictly_beats_gos_table

example : ∀ i : Fin 21, 0 < gNorm2 (Cert_GoS_7x21.witness i) := Cert_GoS_7x21.witness_all_nonzero
example :
    ∀ i j : Fin 21, i.val < j.val →
      Cert_GoS_7x21.exactDen * gOverlap2 (Cert_GoS_7x21.witness i) (Cert_GoS_7x21.witness j) ≤
      Cert_GoS_7x21.exactNum * (gNorm2 (Cert_GoS_7x21.witness i) * gNorm2 (Cert_GoS_7x21.witness j)) :=
  Cert_GoS_7x21.witness_coherence_cert
example : Cert_GoS_7x21.exactNum * Cert_GoS_7x21.gosTableMuSqDen < Cert_GoS_7x21.gosTableMuSqNum * Cert_GoS_7x21.exactDen :=
  Cert_GoS_7x21.witness_strictly_beats_gos_table

/-! ## Theorem Family 7: Exact `10^-20` PSLQ Minimal-Polynomial IVT Root Isolation (`certs.Cert_MinPoly_*`) -/

example :
    Cert_MinPoly_3x5.bracketLo < Cert_MinPoly_3x5.bracketHi ∧
    Cert_MinPoly_3x5.evalHomogP Cert_MinPoly_3x5.bracketLo Cert_MinPoly_3x5.scaleD *
      Cert_MinPoly_3x5.evalHomogP Cert_MinPoly_3x5.bracketHi Cert_MinPoly_3x5.scaleD < 0 :=
  Cert_MinPoly_3x5.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_3x8.bracketLo < Cert_MinPoly_3x8.bracketHi ∧
    Cert_MinPoly_3x8.evalHomogP Cert_MinPoly_3x8.bracketLo Cert_MinPoly_3x8.scaleD *
      Cert_MinPoly_3x8.evalHomogP Cert_MinPoly_3x8.bracketHi Cert_MinPoly_3x8.scaleD < 0 :=
  Cert_MinPoly_3x8.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_3x15.bracketLo < Cert_MinPoly_3x15.bracketHi ∧
    Cert_MinPoly_3x15.evalHomogP Cert_MinPoly_3x15.bracketLo Cert_MinPoly_3x15.scaleD *
      Cert_MinPoly_3x15.evalHomogP Cert_MinPoly_3x15.bracketHi Cert_MinPoly_3x15.scaleD < 0 :=
  Cert_MinPoly_3x15.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_4x6.bracketLo < Cert_MinPoly_4x6.bracketHi ∧
    Cert_MinPoly_4x6.evalHomogP Cert_MinPoly_4x6.bracketLo Cert_MinPoly_4x6.scaleD *
      Cert_MinPoly_4x6.evalHomogP Cert_MinPoly_4x6.bracketHi Cert_MinPoly_4x6.scaleD < 0 :=
  Cert_MinPoly_4x6.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_4x9.bracketLo < Cert_MinPoly_4x9.bracketHi ∧
    Cert_MinPoly_4x9.evalHomogP Cert_MinPoly_4x9.bracketLo Cert_MinPoly_4x9.scaleD *
      Cert_MinPoly_4x9.evalHomogP Cert_MinPoly_4x9.bracketHi Cert_MinPoly_4x9.scaleD < 0 :=
  Cert_MinPoly_4x9.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_4x12.bracketLo < Cert_MinPoly_4x12.bracketHi ∧
    Cert_MinPoly_4x12.evalHomogP Cert_MinPoly_4x12.bracketLo Cert_MinPoly_4x12.scaleD *
      Cert_MinPoly_4x12.evalHomogP Cert_MinPoly_4x12.bracketHi Cert_MinPoly_4x12.scaleD < 0 :=
  Cert_MinPoly_4x12.minpoly_root_isolated_1e20

example :
    Cert_MinPoly_7x10.bracketLo < Cert_MinPoly_7x10.bracketHi ∧
    Cert_MinPoly_7x10.evalHomogP Cert_MinPoly_7x10.bracketLo Cert_MinPoly_7x10.scaleD *
      Cert_MinPoly_7x10.evalHomogP Cert_MinPoly_7x10.bracketHi Cert_MinPoly_7x10.scaleD < 0 :=
  Cert_MinPoly_7x10.minpoly_root_isolated_1e20

/-! ## Strict Constructive Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`) -/

/-- info: 'ComplexProjective.complex_welch_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.complex_welch_bound

/-- info: 'ComplexProjective.exists_nontrivial_lin_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.exists_nontrivial_lin_dep

/-- info: 'ComplexProjective.complex_orthoplex_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.complex_orthoplex_bound

/-- info: 'ComplexProjective.complex_levenshtein2_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.complex_levenshtein2_bound

/-- info: 'ComplexProjective.weighted_naimark_coherence_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.weighted_naimark_coherence_ratio

/-- info: 'ComplexProjective.witness_4_6_exact_kkt_and_nontight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.witness_4_6_exact_kkt_and_nontight

/-- info: 'ComplexProjective.witness_3_5_exact_kkt_and_nontight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.witness_3_5_exact_kkt_and_nontight

/-- info: 'ComplexProjective.evalBivar_nonpos_of_piecewise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.evalBivar_nonpos_of_piecewise

/-- info: 'ComplexProjective.delsarte_jacobi_tier1b_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.delsarte_jacobi_tier1b_bound

/-- info: 'ComplexProjectiveCerts.hoggar64_sic_povm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.hoggar64_sic_povm

/-- info: 'ComplexProjectiveCerts.mub_4_20_orthoplex_sharp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.mub_4_20_orthoplex_sharp

/-- info: 'ComplexProjectiveCerts.hesse_3_9_sic_povm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.hesse_3_9_sic_povm

/-- info: 'ComplexProjectiveCerts.mub_3_12_orthoplex_sharp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.mub_3_12_orthoplex_sharp

/-- info: 'ComplexProjectiveCerts.etf_3_6_welch_sharp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.etf_3_6_welch_sharp

/-- info: 'ComplexProjectiveCerts.etf_4_7_welch_sharp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.etf_4_7_welch_sharp

/-- info: 'ComplexProjectiveCerts.zauner_4_16_sic_povm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.zauner_4_16_sic_povm

/-- info: 'ComplexProjectiveCerts.delsarte_tier1b_3_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.delsarte_tier1b_3_14

/-- info: 'ComplexProjectiveCerts.delsarte_tier1b_3_21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.delsarte_tier1b_3_21

/-- info: 'ComplexProjectiveCerts.delsarte_tier1b_3_39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.delsarte_tier1b_3_39

/-- info: 'ComplexProjectiveCerts.delsarte_tier1b_4_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.delsarte_tier1b_4_41

/-- info: 'ComplexProjectiveCerts.delsarte_tier1b_4_49' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.delsarte_tier1b_4_49

/-- info: 'Cert_Exact_6x48_Zeta42.Z42.cyclotomic_relations_hold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.Z42.cyclotomic_relations_hold

/-- info: 'Cert_Exact_6x48_Zeta42.gaussSum_exact_spectrum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.gaussSum_exact_spectrum

/-- info: 'Cert_Exact_6x48_Zeta42.vec48_exact_norms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.vec48_exact_norms

/-- info: 'Cert_Exact_6x48_Zeta42.gauss_sum_6x48_exact_coherence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.gauss_sum_6x48_exact_coherence

/-- info: 'Cert_Exact_6x48_Zeta42.gauss_sum_6x48_is_tight_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.gauss_sum_6x48_is_tight_frame

/-- info: 'Cert_Exact_6x48_Zeta42.gauss_sum_6x48_beats_all_six_live_gos_records' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.gauss_sum_6x48_beats_all_six_live_gos_records

/-- info: 'Cert_Exact_3x15_Tight.ring_relations_hold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.ring_relations_hold

/-- info: 'Cert_Exact_3x15_Tight.vec15_exact_norms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.vec15_exact_norms

/-- info: 'Cert_Exact_3x15_Tight.exact_3x15_coherence_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.exact_3x15_coherence_bound

/-- info: 'Cert_Exact_3x15_Tight.exact_3x15_four_value_spectrum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.exact_3x15_four_value_spectrum

/-- info: 'Cert_Exact_3x15_Tight.exact_3x15_is_tight_frame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.exact_3x15_is_tight_frame

/-- info: 'Cert_Exact_3x15_Tight.exact_3x15_minpoly_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.exact_3x15_minpoly_identity

/-- info: 'Cert_Exact_4x9_Algebraic.exact_4x9_minpoly' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.exact_4x9_minpoly

/-- info: 'Cert_Exact_4x9_Algebraic.exact_4x9_orbit6_identities' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.exact_4x9_orbit6_identities

/-- info: 'Cert_Exact_4x9_Algebraic.exact_4x9_cross_orbit_square_and_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.exact_4x9_cross_orbit_square_and_sum

/-- info: 'Cert_Exact_4x9_Algebraic.exact_4x9_heron_triangle_feasibility' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.exact_4x9_heron_triangle_feasibility

/-- info: 'Cert_Exact_4x12_Cubic.exact_4x12_cubic_frame_potential_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x12_Cubic.exact_4x12_cubic_frame_potential_identity

/-- info: 'Cert_Exact_4x12_Cubic.exact_4x12_dual_root_isolation_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x12_Cubic.exact_4x12_dual_root_isolation_1e20

/-- info: 'Cert_Exact_4x12_Cubic.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x12_Cubic.witness_all_nonzero

/-- info: 'Cert_Exact_4x12_Cubic.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x12_Cubic.witness_coherence_cert

/-- info: 'Cert_Exact_4x12_Cubic.witness_agrees_with_cubic_root_1e7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x12_Cubic.witness_agrees_with_cubic_root_1e7

/-- info: 'Cert_GoS_3x22.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_3x22.witness_all_nonzero

/-- info: 'Cert_GoS_3x22.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_3x22.witness_coherence_cert

/-- info: 'Cert_GoS_3x22.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_3x22.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_4x11.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x11.witness_all_nonzero

/-- info: 'Cert_GoS_4x11.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x11.witness_coherence_cert

/-- info: 'Cert_GoS_4x11.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x11.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_4x22.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x22.witness_all_nonzero

/-- info: 'Cert_GoS_4x22.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x22.witness_coherence_cert

/-- info: 'Cert_GoS_4x22.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_4x22.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_6x15.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x15.witness_all_nonzero

/-- info: 'Cert_GoS_6x15.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x15.witness_coherence_cert

/-- info: 'Cert_GoS_6x15.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x15.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_6x19.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x19.witness_all_nonzero

/-- info: 'Cert_GoS_6x19.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x19.witness_coherence_cert

/-- info: 'Cert_GoS_6x19.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x19.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_6x20.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x20.witness_all_nonzero

/-- info: 'Cert_GoS_6x20.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x20.witness_coherence_cert

/-- info: 'Cert_GoS_6x20.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_6x20.witness_strictly_beats_gos_table

/-- info: 'Cert_GoS_7x21.witness_all_nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_7x21.witness_all_nonzero

/-- info: 'Cert_GoS_7x21.witness_coherence_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_7x21.witness_coherence_cert

/-- info: 'Cert_GoS_7x21.witness_strictly_beats_gos_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_GoS_7x21.witness_strictly_beats_gos_table

/-- info: 'Cert_MinPoly_3x5.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_3x5.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_3x8.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_3x8.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_3x15.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_3x15.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_4x6.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_4x6.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_4x9.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_4x9.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_4x12.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_4x12.minpoly_root_isolated_1e20

/-- info: 'Cert_MinPoly_7x10.minpoly_root_isolated_1e20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_MinPoly_7x10.minpoly_root_isolated_1e20

end ComplexProjective.Challenge
