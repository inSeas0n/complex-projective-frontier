import ComplexProjective
import ComplexProjectiveCerts
import certs.Cert_Exact_3x15_Tight
import certs.Cert_Exact_4x9_Algebraic
import certs.Cert_Exact_4x12_Cubic
import certs.Cert_Exact_6x48_Zeta42
import certs.Cert_GoS_3x22
import certs.Cert_GoS_4x11
import certs.Cert_GoS_4x22
import certs.Cert_GoS_6x15
import certs.Cert_GoS_6x19
import certs.Cert_GoS_6x20
import certs.Cert_GoS_7x21
import certs.Cert_MinPoly_3x5
import certs.Cert_MinPoly_3x8
import certs.Cert_MinPoly_3x15
import certs.Cert_MinPoly_4x6
import certs.Cert_MinPoly_4x9
import certs.Cert_MinPoly_4x12
import certs.Cert_MinPoly_7x10

/-!
# Complex-Projective-Frontier Umbrella Module

Pure `Init`-only Lean 4.36.0 (`0` Mathlib) umbrella importing all 20 production
formalization and certificate modules of `complex-projective-frontier` with zero
namespace collisions:
- `ComplexProjective`: Tier 1a universal harmonic-tensor bounds (Welch, Orthoplex,
  Levenshtein-2, weighted Naimark, non-tight `(3,5)` / `(4,6)` KKT proofs) and
  Tier 1b conditional Degree-3..8 Delsarte-Jacobi LP verifier.
- `ComplexProjectiveCerts`: Classical designs (Hoggar `(8,64)`, MUB `(4,20)` / `(3,12)`,
  Hesse `(3,9)`, ETF `(3,6)` / `(4,7)`, Zauner `(4,16)`) and 5 flagship Tier 1b
  Degree-8 Delsarte-Jacobi lower-bound certificates.
- `certs.Cert_Exact_*`: Exact algebraic certificates in `Z[zeta_42]` (`(6,48)`),
  `Z[sqrt 17, sqrt 2, sqrt(7 - sqrt 17), i]` (`(3,15)`), `Z[sqrt 29]` (`(4,9)`),
  and the `(4,12)` cubic resultant + BigInt witness.
- `certs.Cert_GoS_*`: 7 exact `10^8`-grid Gaussian-integer GameofSloanes record certificates.
- `certs.Cert_MinPoly_*`: 7 exact `10^-20` IVT minimal-polynomial root-isolation certificates.
-/
