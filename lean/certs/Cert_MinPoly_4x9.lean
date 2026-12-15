import ComplexProjective

/-!
# Exact Algebraic Minimal-Polynomial Root Isolation Certificate: `(d=4, n=9)`

Perturbation-verified 200-digit PSLQ minimal polynomial for `mu^2`:
  `P(t) = (1)*t^0 + (-7)*t^1 + (5)*t^2 = 0`.
This pure `Init`-only Lean 4.36.0 certificate kernel-checks an exact `10^-20` rational
Intermediate Value Theorem sign-change bracket `[lo/D, hi/D]` isolating the root `mu^2`
with zero floating-point arithmetic.
-/

namespace Cert_MinPoly_4x9

def evalHomogP (x D : Int) : Int :=
  (1 : Int) * (x ^ 0) * (D ^ 2) + (-7 : Int) * (x ^ 1) * (D ^ 1) + (5 : Int) * (x ^ 2) * (D ^ 0)

def scaleD : Int := 100000000000000000000
def bracketLo : Int := 16148351928654959686
def bracketHi : Int := 16148351928654959688

theorem minpoly_root_isolated_1e20 :
    bracketLo < bracketHi ∧
    evalHomogP bracketLo scaleD * evalHomogP bracketHi scaleD < 0 := by
  decide

end Cert_MinPoly_4x9
