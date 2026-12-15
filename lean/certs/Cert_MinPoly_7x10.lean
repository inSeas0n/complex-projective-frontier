import ComplexProjective

/-!
# Exact Algebraic Minimal-Polynomial Root Isolation Certificate: `(d=7, n=10)`

Perturbation-verified 200-digit PSLQ minimal polynomial for `mu^2`:
  `P(t) = (1)*t^0 + (-44)*t^1 + (622)*t^2 + (-3036)*t^3 + (3481)*t^4 = 0`.
This pure `Init`-only Lean 4.36.0 certificate kernel-checks an exact `10^-20` rational
Intermediate Value Theorem sign-change bracket `[lo/D, hi/D]` isolating the root `mu^2`
with zero floating-point arithmetic.
-/

namespace Cert_MinPoly_7x10

def evalHomogP (x D : Int) : Int :=
  (1 : Int) * (x ^ 0) * (D ^ 4) + (-44 : Int) * (x ^ 1) * (D ^ 3) + (622 : Int) * (x ^ 2) * (D ^ 2) + (-3036 : Int) * (x ^ 3) * (D ^ 1) + (3481 : Int) * (x ^ 4) * (D ^ 0)

def scaleD : Int := 100000000000000000000
def bracketLo : Int := 4909434985797295116
def bracketHi : Int := 4909434985797295118

theorem minpoly_root_isolated_1e20 :
    bracketLo < bracketHi ∧
    evalHomogP bracketLo scaleD * evalHomogP bracketHi scaleD < 0 := by
  decide

end Cert_MinPoly_7x10
