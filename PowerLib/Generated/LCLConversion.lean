import PowerLib.Attributes

/-! # Generated LCL parameter conversion

The executable conversion of the LCL filter between circuit parameters and state-space
parameters, generated: the RL branch conversion on each of the two
branches and the reciprocal on the capacitance. The file is generated; Lean independently checks
the endpoint contract.

Model boundary.
* Parametric in the coefficient domain `Scalar` and the positive scaling factors `Unit`, with
  arbitrary operations `scale` and `reciprocal`; `PowerLib/Passive/LCL.lean` instantiates them on
  the reals.
* No dynamics: a map of parameters only.

Source: LCL filter: circuit parameters ↔ state-space
parameters, reusing the RL branch conversion.

Results.
* `convertLCL` and its endpoint contract `convertLCL_spec`.
-/

namespace PowerLib.Generated

def convertLCL {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : ((Scalar × Unit) × (Scalar × Unit)) × Unit) :
    ((Scalar × Unit) × (Scalar × Unit)) × Unit :=
  ((((scale x.1.1.1 (reciprocal x.1.1.2)), (reciprocal x.1.1.2)), ((scale x.1.2.1 (reciprocal x.1.2.2)), (reciprocal x.1.2.2))), (reciprocal x.2))

-- Lean independently checks the endpoint contract.
@[tmio T, simp, powerlib_foundation] theorem convertLCL_spec {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : ((Scalar × Unit) × (Scalar × Unit)) × Unit) :
    convertLCL scale reciprocal x =
      (((scale x.1.1.1 (reciprocal x.1.1.2), reciprocal x.1.1.2),
        (scale x.1.2.1 (reciprocal x.1.2.2), reciprocal x.1.2.2)), reciprocal x.2) := rfl

end PowerLib.Generated
