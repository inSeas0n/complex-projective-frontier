import ComplexProjectiveUmbrella
import certs.NonVacuity

/-!
# Proof-Graph Closure Axiom Audit (`VerifyAxioms.lean`)

Complements `Challenge.lean` (70 headline theorems) by pinning `#print axioms` on the
remaining 33 positive declarations (19 core/non-vacuity declarations plus 14 exact
ring-law theorems closing ESC-12 copy-shadowing across `ComplexProjective`,
`ComplexProjectiveCerts`, `certs.Cert_Exact_6x48_Zeta42`, `certs.Cert_Exact_3x15_Tight`,
`certs.Cert_Exact_4x9_Algebraic`, and `certs.NonVacuity`).
Every pinned declaration depends strictly on a subset of `{propext, Quot.sound}`
(`0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
-/

/-- info: 'ComplexProjective.GInt.instAddGInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.instAddGInt

/-- info: 'ComplexProjective.GInt.instSubGInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.instSubGInt

/-- info: 'ComplexProjective.GInt.instNegGInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.instNegGInt

/-- info: 'ComplexProjective.GInt.instMulGInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.instMulGInt

/-- info: 'ComplexProjective.GInt.neg_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.neg_re

/-- info: 'ComplexProjective.GInt.neg_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.neg_im

/-- info: 'ComplexProjective.gNorm2_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.gNorm2_nonneg

/-- info: 'ComplexProjective.FarkasKKTData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.FarkasKKTData

/-- info: 'ComplexProjectiveCerts.EInt.conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.EInt.conj

/-- info: 'ComplexProjectiveCerts.EInt.norm2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.EInt.norm2

/-- info: 'ComplexProjectiveCerts.Zeta7.coeff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.Zeta7.coeff

/-- info: 'ComplexProjectiveCerts.Zeta7.conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.Zeta7.conj

/-- info: 'ComplexProjectiveCerts.RingRS.neg_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.RingRS.neg_sub

/-- info: 'ComplexProjectiveCerts.RingRS.add_neg_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.RingRS.add_neg_left

/-- info: 'Cert_Exact_3x15_Tight.C17' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.C17

/-- info: 'Cert_Exact_4x9_Algebraic.Z29' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.Z29

/-- info: 'ComplexProjectiveCerts.NonVacuity.validBasis2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.NonVacuity.validBasis2

/-- info: 'ComplexProjectiveCerts.NonVacuity.nonvacuous_welch_basis2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.NonVacuity.nonvacuous_welch_basis2

/-- info: 'ComplexProjectiveCerts.NonVacuity.nonvacuous_orthoplex_mub4_20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.NonVacuity.nonvacuous_orthoplex_mub4_20

/-- info: 'ComplexProjective.GInt.add_comm_def' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.add_comm_def

/-- info: 'ComplexProjective.GInt.sub_eq_add_neg_def' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.sub_eq_add_neg_def

/-- info: 'ComplexProjective.GInt.mul_one_def' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.mul_one_def

/-- info: 'ComplexProjective.GInt.conj_involutive_def' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjective.GInt.conj_involutive_def

/-- info: 'ComplexProjectiveCerts.EInt.add_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.EInt.add_comm

/-- info: 'ComplexProjectiveCerts.EInt.conj_norm2_omega' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.EInt.conj_norm2_omega

/-- info: 'ComplexProjectiveCerts.PhiInt.ring_unit_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.PhiInt.ring_unit_laws

/-- info: 'ComplexProjectiveCerts.Zeta7.unit_root_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.Zeta7.unit_root_laws

/-- info: 'ComplexProjectiveCerts.RingRS.unit_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComplexProjectiveCerts.RingRS.unit_laws

/-- info: 'Cert_Exact_6x48_Zeta42.Z7.ofInt_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.Z7.ofInt_one

/-- info: 'Cert_Exact_6x48_Zeta42.Z42.ofInt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_6x48_Zeta42.Z42.ofInt_zero

/-- info: 'Cert_Exact_3x15_Tight.R17.ring_unit_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.R17.ring_unit_laws

/-- info: 'Cert_Exact_3x15_Tight.C17.ring_unit_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_3x15_Tight.C17.ring_unit_laws

/-- info: 'Cert_Exact_4x9_Algebraic.Z29.ring_unit_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cert_Exact_4x9_Algebraic.Z29.ring_unit_laws
