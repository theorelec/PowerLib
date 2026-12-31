import PowerLib.Upstream.Mathlib
import PowerLib.Attributes
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Adapted, progressive and predictable processes; finite-dimensional laws

The measurability classes of stochastic processes and the determination of a process law by its
finite-dimensional distributions. Mathlib proves them in the generality the library needs; this
module declares nothing and records the Mathlib theorems that are applied directly.

Scope.
* Probability theory, not an engineering result.
* No declarations of its own: every result below is a Mathlib theorem, used under its own name.
-/
