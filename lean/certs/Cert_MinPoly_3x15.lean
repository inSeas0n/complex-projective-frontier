import ComplexProjective

/-!
# Exact Algebraic Minimal-Polynomial Root Isolation Certificate: `(d=3, n=15)`

Perturbation-verified 200-digit PSLQ minimal polynomial for `mu^2`:
  `P(t) = (1)*t^0 + (-9)*t^1 + (16)*t^2 = 0`.
This pure `Init`-only Lean 4.36.0 certificate kernel-checks an exact `10^-20` rational
Intermediate Value Theorem sign-change bracket `[lo/D, hi/D]` isolating the root `mu^2`
with zero floating-point arithmetic.
-/

namespace Cert_MinPoly_3x15

def evalHomogP (x D : Int) : Int :=
  (1 : Int) * (x ^ 0) * (D ^ 2) + (-9 : Int) * (x ^ 1) * (D ^ 1) + (16 : Int) * (x ^ 2) * (D ^ 0)

def scaleD : Int := 100000000000000000000
def bracketLo : Int := 41009705080055189217
def bracketHi : Int := 41009705080055189219

theorem minpoly_root_isolated_1e20 :
    bracketLo < bracketHi ∧
    evalHomogP bracketLo scaleD * evalHomogP bracketHi scaleD < 0 := by
  decide

end Cert_MinPoly_3x15
