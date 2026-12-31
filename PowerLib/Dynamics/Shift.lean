import PowerLib.Flow.Basic
import PowerLib.Dynamics.SpaceTime

/-! # Moving an equilibrium to the origin

Each behavioural sentence of the Flow semantics holds for `f` at `e` exactly when it holds for
`z ↦ f (z + e)` at `0` (`Flow.Property.holds_shift_iff`). Model families read about a non-zero
operating point use it to place the operating point at the origin, where the sentences of the
library are interpreted.

Scope.
* Generic foundation, independent of any model: autonomous fields `f : ℝⁿ → ℝⁿ` on
  `ℝⁿ = EuclideanSpace ℝ (Fin n)`, read through the Flow semantics.
-/

noncomputable section

namespace PowerLib.Flow

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- Every behavioural sentence of the Flow semantics is invariant under moving the equilibrium to
the origin: the sentence holds for `f` at `e` exactly when it holds for `z ↦ f (z + e)` at `0`. -/
@[tmio T, powerlib_foundation] theorem Property.holds_shift_iff {f : ℝⁿ → ℝⁿ} {e : ℝⁿ}
    (P : Property) :
    P.Holds (fun z => f (z + e)) 0 ↔ P.Holds f e := by
  have h := Dynamics.holds_spaceTime_iff one_pos (ContinuousLinearEquiv.refl ℝ ℝⁿ) (-e)
    (P := P) (Or.inr rfl) (f := f) (x := e)
  have hf : (1 : ℝ) • Dynamics.transportField (ContinuousLinearEquiv.refl ℝ ℝⁿ) (-e) f =
      fun z => f (z + e) := by
    funext z
    simp [Dynamics.transportField]
  have hx : Dynamics.affineCoord (ContinuousLinearEquiv.refl ℝ ℝⁿ) (-e) e = 0 := by
    simp [Dynamics.affineCoord]
  rwa [Property.timeScale_one, hf, hx] at h

end PowerLib.Flow

namespace PowerLib.Dynamics

open PowerLib.Flow (GloballyExponentiallyStable)

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

@[tmio T, powerlib_foundation] theorem globallyExponentiallyStable_shift_iff {f : ℝⁿ → ℝⁿ}
    {e : ℝⁿ} :
    GloballyExponentiallyStable (fun z => f (z + e)) 0 ↔ GloballyExponentiallyStable f e :=
  Flow.Property.holds_shift_iff .globallyExponentiallyStable

end PowerLib.Dynamics
