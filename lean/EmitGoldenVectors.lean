import ComplexProjectiveUmbrella

/-!
# Differential Refinement Golden Vector Emitter (`EmitGoldenVectors.lean`)

Pure `Init`-only Lean 4.36.0 (`0` Mathlib, `0` `sorry`, `0` `native_decide`) emitter
producing `25` canonical positive (`accept`) and negative (`reject`) golden vectors
directly from the proved Lean kernel evaluators in `ComplexProjectiveUmbrella`:
- Universal harmonic-tensor bounds: Complex Welch (`C1`), Complex Orthoplex,
  Complex Levenshtein-2 (`C2`),
- Classical designs: Hoggar `(8, 64)` SIC-POVM, Hesse `(3, 9)` SIC-POVM,
  Zauner `(4, 16)` SIC-POVM,
- Exact algebraic discovery: `Z[zeta_42]` `(6, 48)` Gauss-sum AMUB,
- Exact `10^8`-grid BigInt GameofSloanes witnesses (`4x11`, `7x21`, `3x22`).

Run strictly from `lean/`:
  `lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace EmitGoldenVectors

open ComplexProjective
open ComplexProjectiveCerts

private def gvBool (b : Bool) : String :=
  if b then "true" else "false"

private def gvStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def gvIntList (xs : List Int) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def gvGInt (z : GInt) : String :=
  "[" ++ toString z.re ++ ", " ++ toString z.im ++ "]"

private def gvFinGIntList : (d : Nat) → GVec d → List GInt
  | 0, _ => []
  | k + 1, u => gvFinGIntList k (fun i => u i.castSucc) ++ [u (Fin.last k)]

private def gvGVec {d : Nat} (u : GVec d) : String :=
  "[" ++ String.intercalate ", " ((gvFinGIntList d u).map gvGInt) ++ "]"

private def gvEInt (x : EInt) : String :=
  "[" ++ toString x.a ++ ", " ++ toString x.b ++ "]"

private def gvEVec3 (u : Fin 3 → EInt) : String :=
  "[" ++ gvEInt (u ⟨0, by decide⟩) ++ ", " ++ gvEInt (u ⟨1, by decide⟩) ++ ", " ++ gvEInt (u ⟨2, by decide⟩) ++ "]"

private def gvRingRS (x : RingRS) : String :=
  gvIntList [x.a0, x.a1, x.a2, x.a3, x.a4, x.a5, x.a6, x.a7]

private def gvZ7 (x : Cert_Exact_6x48_Zeta42.Z7) : String :=
  gvIntList [x.c0, x.c1, x.c2, x.c3, x.c4, x.c5]

private def gvZ42 (x : Cert_Exact_6x48_Zeta42.Z42) : String :=
  "{\"a\": " ++ gvZ7 x.a ++ ", \"b\": " ++ gvZ7 x.b ++ "}"

private def gvWelchRow (name : String) (d n : Nat) (n0 tmax : Int) : String :=
  let c1Val := C1 (d : Int) (n0 * n0) tmax
  let lhs := ((n : Int) - (d : Int)) * (n0 * n0)
  let rhs := (d : Int) * ((n : Int) - 1) * tmax
  let holds := decide (lhs ≤ rhs)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"welch_bound\",\n" ++
  "      \"expected_accept\": " ++ gvBool holds ++ ",\n" ++
  "      \"d\": " ++ toString d ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"n0\": " ++ toString n0 ++ ",\n" ++
  "      \"tmax\": " ++ toString tmax ++ ",\n" ++
  "      \"c1\": " ++ toString c1Val ++ ",\n" ++
  "      \"lhs\": " ++ toString lhs ++ ",\n" ++
  "      \"rhs\": " ++ toString rhs ++ ",\n" ++
  "      \"holds\": " ++ gvBool holds ++ "\n" ++
  "    }"

private def gvOrthoplexRow (name : String) (d n : Nat) (n0 tmax : Int) : String :=
  let applicable := decide (d * d < n)
  let lhs := n0 * n0
  let rhs := (d : Int) * tmax
  let holds := applicable && decide (lhs ≤ rhs)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"orthoplex_bound\",\n" ++
  "      \"expected_accept\": " ++ gvBool holds ++ ",\n" ++
  "      \"d\": " ++ toString d ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"n0\": " ++ toString n0 ++ ",\n" ++
  "      \"tmax\": " ++ toString tmax ++ ",\n" ++
  "      \"applicable\": " ++ gvBool applicable ++ ",\n" ++
  "      \"lhs\": " ++ toString lhs ++ ",\n" ++
  "      \"rhs\": " ++ toString rhs ++ ",\n" ++
  "      \"holds\": " ++ gvBool holds ++ "\n" ++
  "    }"

private def gvLev2Row (name : String) (d n : Nat) (n0 tmax : Int) : String :=
  let c2Val := C2 (d : Int) (n0 * n0) tmax
  let lhs := (2 * (n : Int) - (d : Int) * ((d : Int) + 1)) * (n0 * n0)
  let rhs := ((d : Int) + 1) * ((n : Int) - (d : Int)) * tmax
  let holds := decide (lhs ≤ rhs)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"levenshtein2_bound\",\n" ++
  "      \"expected_accept\": " ++ gvBool holds ++ ",\n" ++
  "      \"d\": " ++ toString d ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"n0\": " ++ toString n0 ++ ",\n" ++
  "      \"tmax\": " ++ toString tmax ++ ",\n" ++
  "      \"c2\": " ++ toString c2Val ++ ",\n" ++
  "      \"lhs\": " ++ toString lhs ++ ",\n" ++
  "      \"rhs\": " ++ toString rhs ++ ",\n" ++
  "      \"holds\": " ++ gvBool holds ++ "\n" ++
  "    }"

private def gvHoggarRow (name : String) (p q : Fin 64) (tamper : Bool) : String :=
  let vpRaw := hoggar64 p
  let vp : GVec 8 :=
    if tamper then fun k => if k.val = 0 then GInt.add (vpRaw k) GInt.one else vpRaw k
    else vpRaw
  let vq := hoggar64 q
  let np := gNorm2 vp
  let nq := gNorm2 vq
  let dotVal := gDot vp vq
  let ov := gOverlap2 vp vq
  let valid :=
    decide (np = 6) && decide (nq = 6) &&
    (if p = q then decide (ov = 36) else decide (ov = 4))
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"hoggar64_sic\",\n" ++
  "      \"expected_accept\": " ++ gvBool valid ++ ",\n" ++
  "      \"p\": " ++ toString p.val ++ ",\n" ++
  "      \"q\": " ++ toString q.val ++ ",\n" ++
  "      \"tampered\": " ++ gvBool tamper ++ ",\n" ++
  "      \"vec_p\": " ++ gvGVec vp ++ ",\n" ++
  "      \"vec_q\": " ++ gvGVec vq ++ ",\n" ++
  "      \"norm2_p\": " ++ toString np ++ ",\n" ++
  "      \"norm2_q\": " ++ toString nq ++ ",\n" ++
  "      \"dot\": " ++ gvGInt dotVal ++ ",\n" ++
  "      \"overlap2\": " ++ toString ov ++ ",\n" ++
  "      \"valid_sic\": " ++ gvBool valid ++ "\n" ++
  "    }"

private def gvHesseRow (name : String) (i j : Fin 9) (tamper : Bool) : String :=
  let viRaw := hesse3_9 i
  let vi : Fin 3 → EInt :=
    if tamper then fun r => if r.val = 0 then EInt.add (viRaw r) ⟨1, 0⟩ else viRaw r
    else viRaw
  let vj := hesse3_9 j
  let ni := eNorm2_3 vi
  let nj := eNorm2_3 vj
  let inn := eInner3 vi vj
  let ov := eOverlap2_3 vi vj
  let valid :=
    decide (ni = 2) && decide (nj = 2) &&
    (if i = j then decide (ov = 4) else decide (ov = 1))
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"hesse9_sic\",\n" ++
  "      \"expected_accept\": " ++ gvBool valid ++ ",\n" ++
  "      \"i\": " ++ toString i.val ++ ",\n" ++
  "      \"j\": " ++ toString j.val ++ ",\n" ++
  "      \"tampered\": " ++ gvBool tamper ++ ",\n" ++
  "      \"vec_i\": " ++ gvEVec3 vi ++ ",\n" ++
  "      \"vec_j\": " ++ gvEVec3 vj ++ ",\n" ++
  "      \"norm2_i\": " ++ toString ni ++ ",\n" ++
  "      \"norm2_j\": " ++ toString nj ++ ",\n" ++
  "      \"inner\": " ++ gvEInt inn ++ ",\n" ++
  "      \"overlap2\": " ++ toString ov ++ ",\n" ++
  "      \"valid_sic\": " ++ gvBool valid ++ "\n" ++
  "    }"

private def gvZaunerRow (name : String) (i j : Fin 16) (scaleFactor : Int) : String :=
  let inn := rscInner4 (zauner4_16 i) (zauner4_16 j)
  let n2 := inn.norm2
  let scaled := RingRS.scale scaleFactor n2
  let n0Sq := RingRS.mul zaunerN0 zaunerN0
  let valid :=
    if i = j then decide (inn = ⟨zaunerN0, RingRS.zero⟩)
    else decide (scaled = n0Sq)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"zauner16_sic\",\n" ++
  "      \"expected_accept\": " ++ gvBool valid ++ ",\n" ++
  "      \"i\": " ++ toString i.val ++ ",\n" ++
  "      \"j\": " ++ toString j.val ++ ",\n" ++
  "      \"scale_factor\": " ++ toString scaleFactor ++ ",\n" ++
  "      \"inner_re\": " ++ gvRingRS inn.re ++ ",\n" ++
  "      \"inner_im\": " ++ gvRingRS inn.im ++ ",\n" ++
  "      \"inner_norm2\": " ++ gvRingRS n2 ++ ",\n" ++
  "      \"scaled_norm2\": " ++ gvRingRS scaled ++ ",\n" ++
  "      \"n0_sq\": " ++ gvRingRS n0Sq ++ ",\n" ++
  "      \"valid_sic\": " ++ gvBool valid ++ "\n" ++
  "    }"

private def gvZeta42GaussRow (name : String) (dt dc : Nat) : String :=
  let gs := Cert_Exact_6x48_Zeta42.gaussSum dt dc
  let nsq := Cert_Exact_6x48_Zeta42.Z42.normSq gs
  let expected := Cert_Exact_6x48_Zeta42.gaussSumNormInt dt dc
  let valid := decide (nsq = Cert_Exact_6x48_Zeta42.Z42.ofInt expected)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"zeta42_gauss_sum\",\n" ++
  "      \"expected_accept\": " ++ gvBool valid ++ ",\n" ++
  "      \"dt\": " ++ toString dt ++ ",\n" ++
  "      \"dc\": " ++ toString dc ++ ",\n" ++
  "      \"gauss_sum\": " ++ gvZ42 gs ++ ",\n" ++
  "      \"norm_sq\": " ++ gvZ42 nsq ++ ",\n" ++
  "      \"expected_norm_int\": " ++ toString expected ++ ",\n" ++
  "      \"valid\": " ++ gvBool valid ++ "\n" ++
  "    }"

private def gvZeta42PairRow (name : String) (i j : Fin 48) (boundNum : Int) : String :=
  let inn := Cert_Exact_6x48_Zeta42.inner48 i j
  let nsq := Cert_Exact_6x48_Zeta42.Z42.normSq inn
  let ni := Cert_Exact_6x48_Zeta42.norm48Val i
  let nj := Cert_Exact_6x48_Zeta42.norm48Val j
  let m := nsq.a.c0
  let isScalar := decide (nsq = Cert_Exact_6x48_Zeta42.Z42.ofInt m)
  let valid := isScalar && decide (36 * m ≤ boundNum * (ni * nj))
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"zeta42_6x48_pair\",\n" ++
  "      \"expected_accept\": " ++ gvBool valid ++ ",\n" ++
  "      \"i\": " ++ toString i.val ++ ",\n" ++
  "      \"j\": " ++ toString j.val ++ ",\n" ++
  "      \"bound_num\": " ++ toString boundNum ++ ",\n" ++
  "      \"norm_i\": " ++ toString ni ++ ",\n" ++
  "      \"norm_j\": " ++ toString nj ++ ",\n" ++
  "      \"inner\": " ++ gvZ42 inn ++ ",\n" ++
  "      \"norm_sq\": " ++ gvZ42 nsq ++ ",\n" ++
  "      \"norm_sq_int\": " ++ toString m ++ ",\n" ++
  "      \"is_scalar\": " ++ gvBool isScalar ++ ",\n" ++
  "      \"valid\": " ++ gvBool valid ++ "\n" ++
  "    }"

private def gvGoSRow {d : Nat}
    (name cell : String) (n iIdx jIdx : Nat)
    (vi vj : GVec d)
    (exactNum exactDen gosNum gosDen : Int) : String :=
  let ni := gNorm2 vi
  let nj := gNorm2 vj
  let dotVal := gDot vi vj
  let ov := gOverlap2 vi vj
  let certOk := decide (0 < ni) && decide (0 < nj) && decide (exactDen * ov ≤ exactNum * (ni * nj))
  let beatsTable := decide (exactNum * gosDen < gosNum * exactDen)
  "    {\n" ++
  "      \"name\": " ++ gvStr name ++ ",\n" ++
  "      \"kind\": \"gos_witness_pair\",\n" ++
  "      \"cell\": " ++ gvStr cell ++ ",\n" ++
  "      \"expected_accept\": " ++ gvBool (certOk && beatsTable) ++ ",\n" ++
  "      \"d\": " ++ toString d ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"i\": " ++ toString iIdx ++ ",\n" ++
  "      \"j\": " ++ toString jIdx ++ ",\n" ++
  "      \"vec_i\": " ++ gvGVec vi ++ ",\n" ++
  "      \"vec_j\": " ++ gvGVec vj ++ ",\n" ++
  "      \"norm2_i\": " ++ toString ni ++ ",\n" ++
  "      \"norm2_j\": " ++ toString nj ++ ",\n" ++
  "      \"dot\": " ++ gvGInt dotVal ++ ",\n" ++
  "      \"overlap2\": " ++ toString ov ++ ",\n" ++
  "      \"exact_num\": " ++ gvStr (toString exactNum) ++ ",\n" ++
  "      \"exact_den\": " ++ gvStr (toString exactDen) ++ ",\n" ++
  "      \"gos_table_num\": " ++ gvStr (toString gosNum) ++ ",\n" ++
  "      \"gos_table_den\": " ++ gvStr (toString gosDen) ++ ",\n" ++
  "      \"cert_ok\": " ++ gvBool certOk ++ ",\n" ++
  "      \"beats_table\": " ++ gvBool beatsTable ++ "\n" ++
  "    }"

private def gvRows : List String := [
  -- 1. Complex Welch bound (2 accept + 1 reject)
  gvWelchRow "welch_etf_3_6_accept_sharp" 3 6 5 5,
  gvWelchRow "welch_hoggar_8_64_accept_sharp" 8 64 6 4,
  gvWelchRow "welch_3_6_reject_below_bound" 3 6 10 19,

  -- 2. Complex Orthoplex bound (2 accept + 1 reject)
  gvOrthoplexRow "orthoplex_mub_4_20_accept_sharp" 4 20 4 4,
  gvOrthoplexRow "orthoplex_mub_3_12_accept_sharp" 3 12 3 3,
  gvOrthoplexRow "orthoplex_4_17_reject_below_bound" 4 17 4 3,

  -- 3. Complex Levenshtein-2 bound (2 accept + 1 reject)
  gvLev2Row "lev2_3_14_accept_boundary" 3 14 11 44,
  gvLev2Row "lev2_4_25_accept_strict" 4 25 7 15,
  gvLev2Row "lev2_3_14_reject_below_bound" 3 14 11 43,

  -- 4. Hoggar (8, 64) SIC-POVM in Z[i]^8 (2 accept + 1 reject)
  gvHoggarRow "hoggar64_diag_p0_accept" ⟨0, by decide⟩ ⟨0, by decide⟩ false,
  gvHoggarRow "hoggar64_offdiag_p5_q42_accept" ⟨5, by decide⟩ ⟨42, by decide⟩ false,
  gvHoggarRow "hoggar64_tampered_norm_reject" ⟨0, by decide⟩ ⟨1, by decide⟩ true,

  -- 5. Hesse (3, 9) SIC-POVM in Z[omega]^3 (2 accept + 1 reject)
  gvHesseRow "hesse9_diag_i0_accept" ⟨0, by decide⟩ ⟨0, by decide⟩ false,
  gvHesseRow "hesse9_offdiag_i1_j7_accept" ⟨1, by decide⟩ ⟨7, by decide⟩ false,
  gvHesseRow "hesse9_tampered_coord_reject" ⟨1, by decide⟩ ⟨7, by decide⟩ true,

  -- 6. Zauner (4, 16) SIC-POVM in Z[r, s, i]^4 (2 accept + 1 reject)
  gvZaunerRow "zauner16_diag_i0_accept" ⟨0, by decide⟩ ⟨0, by decide⟩ 5,
  gvZaunerRow "zauner16_offdiag_i3_j11_accept" ⟨3, by decide⟩ ⟨11, by decide⟩ 5,
  gvZaunerRow "zauner16_wrong_scale_reject" ⟨3, by decide⟩ ⟨11, by decide⟩ 6,

  -- 7. Z[zeta_42] (6, 48) Gauss-Sum AMUB (2 accept + 1 reject)
  gvZeta42GaussRow "zeta42_6x48_gauss_sum_dt1_dc2_accept" 1 2,
  gvZeta42PairRow "zeta42_6x48_pair_i6_j13_accept_sharp" ⟨6, by decide⟩ ⟨13, by decide⟩ 7,
  gvZeta42PairRow "zeta42_6x48_pair_i6_j13_reject_sub_mu" ⟨6, by decide⟩ ⟨13, by decide⟩ 6,

  -- 8. Exact BigInt GameofSloanes Witnesses (3 accept + 1 reject)
  gvGoSRow "gos_4x11_pair_0_1_accept" "4x11" 11 0 1
    (Cert_GoS_4x11.witness ⟨0, by decide⟩) (Cert_GoS_4x11.witness ⟨1, by decide⟩)
    Cert_GoS_4x11.exactNum Cert_GoS_4x11.exactDen
    Cert_GoS_4x11.gosTableMuSqNum Cert_GoS_4x11.gosTableMuSqDen,
  gvGoSRow "gos_7x21_pair_0_7_accept" "7x21" 21 0 7
    (Cert_GoS_7x21.witness ⟨0, by decide⟩) (Cert_GoS_7x21.witness ⟨7, by decide⟩)
    Cert_GoS_7x21.exactNum Cert_GoS_7x21.exactDen
    Cert_GoS_7x21.gosTableMuSqNum Cert_GoS_7x21.gosTableMuSqDen,
  gvGoSRow "gos_3x22_pair_0_1_accept" "3x22" 22 0 1
    (Cert_GoS_3x22.witness ⟨0, by decide⟩) (Cert_GoS_3x22.witness ⟨1, by decide⟩)
    Cert_GoS_3x22.exactNum Cert_GoS_3x22.exactDen
    Cert_GoS_3x22.gosTableMuSqNum Cert_GoS_3x22.gosTableMuSqDen,
  gvGoSRow "gos_4x11_duplicate_line_reject" "4x11" 11 0 0
    (Cert_GoS_4x11.witness ⟨0, by decide⟩) (Cert_GoS_4x11.witness ⟨0, by decide⟩)
    Cert_GoS_4x11.exactNum Cert_GoS_4x11.exactDen
    Cert_GoS_4x11.gosTableMuSqNum Cert_GoS_4x11.gosTableMuSqDen
]

def gvPayload : String :=
  "{\n" ++
  "  \"schema_version\": \"complex-projective-frontier-golden-v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.36.0\",\n" ++
  "  \"vector_count\": " ++ toString gvRows.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" gvRows ++ "\n" ++
  "  ]\n" ++
  "}\n"

end EmitGoldenVectors

def main : IO Unit := do
  let outPath : System.FilePath := "../artifacts/golden_vectors.json"
  IO.FS.writeBinFile outPath EmitGoldenVectors.gvPayload.toUTF8
  IO.println s!"Emitted {EmitGoldenVectors.gvRows.length} golden vectors to {outPath}"
