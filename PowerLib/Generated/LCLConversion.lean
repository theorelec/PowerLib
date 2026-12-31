-- Generated from the Agda-normalized executable conversion.
-- Agda source SHA-256: ec7e7997e42f163dc38bbd42f9f761cedafbf35f00b41ed347924360fd9390ca
-- RL branch source SHA-256: f03844b95278ea94a3f9f6915dbd26ddcc48f60d9f882ef901ed7e9a4f7ca1b2
import PowerLib.Attributes

/-! # Generated LCL parameter conversion

The executable conversion of the LCL filter between circuit parameters and state-space
parameters, generated from the Agda scaffold: the RL branch conversion on each of the two
branches and the reciprocal on the capacitance. The file is generated; Lean independently checks
the endpoint, not a translation of the Agda proof.

Model boundary.
* Parametric in the coefficient domain `Scalar` and the positive scaling factors `Unit`, with
  arbitrary operations `scale` and `reciprocal`; `PowerLib/Passive/LCL.lean` instantiates them on
  the reals.
* No dynamics: a map of parameters only.

Source: scaffold `PowerLib/Passive/LCLConversion.agda` (LCL filter: circuit parameters ↔ state-space
parameters), reusing the RL branch scaffold `PowerLib/Passive/Conversion.agda`, through the
Agda-normalized executable conversion; the comment lines at the top of this file record the
generator and the SHA-256 of both Agda sources.

Results.
* `convertLCL` and its endpoint contract `convertLCL_spec`.
-/

namespace PowerLib.Generated

def convertLCL {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : ((Scalar × Unit) × (Scalar × Unit)) × Unit) :
    ((Scalar × Unit) × (Scalar × Unit)) × Unit :=
  ((((scale x.1.1.1 (reciprocal x.1.1.2)), (reciprocal x.1.1.2)), ((scale x.1.2.1 (reciprocal x.1.2.2)), (reciprocal x.1.2.2))), (reciprocal x.2))

-- Lean independently checks the endpoint, not a translation of the Agda proof.
@[tmio T, simp, powerlib_foundation] theorem convertLCL_spec {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : ((Scalar × Unit) × (Scalar × Unit)) × Unit) :
    convertLCL scale reciprocal x =
      (((scale x.1.1.1 (reciprocal x.1.1.2), reciprocal x.1.1.2),
        (scale x.1.2.1 (reciprocal x.1.2.2), reciprocal x.1.2.2)), reciprocal x.2) := rfl

end PowerLib.Generated
