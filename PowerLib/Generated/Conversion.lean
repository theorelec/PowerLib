import PowerLib.Attributes

/-! # Generated RL parameter conversion

The executable conversion of the RL branch between state-space parameters `(a, b)` and impedance
parameters `(R, L)`, generated: one executable body serves both directions,
`(x, y) ↦ (scale x (reciprocal y), reciprocal y)`. The file is generated; only its endpoint
contract is checked here, by the Lean kernel.

Model boundary.
* Parametric in the coefficient domain `Scalar` and the positive scaling factors `Unit`, with
  arbitrary operations `scale` and `reciprocal`; `PowerLib/Passive/RL.lean` instantiates them on
  the reals and proves the algebraic laws (involutive reciprocal, cancellation) there.
* No dynamics: a map of parameters only.

Source: RL branch: impedance parameters ↔ state-space
parameters.

Results.
* `convert` and its endpoint contract `convert_spec`.
-/

namespace PowerLib.Generated

def convert {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : Scalar × Unit) : Scalar × Unit :=
  ((scale x.1 (reciprocal x.2)), (reciprocal x.2))

-- The independent endpoint contract is checked by the Lean kernel.
@[tmio T, simp, powerlib_foundation] theorem convert_spec {Scalar Unit : Type} (scale : Scalar → Unit → Scalar)
    (reciprocal : Unit → Unit) (x : Scalar × Unit) :
    convert scale reciprocal x = (scale x.1 (reciprocal x.2), reciprocal x.2) := rfl

end PowerLib.Generated
