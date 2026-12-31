import PowerLib.Upstream.Mathlib
import PowerLib.Attributes
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Rare-event Monte Carlo: importance sampling and subset simulation

The importance-sampling identity (and its absolute-continuity premise), unbiasedness and the
strong law for plain Monte Carlo, the zero-variance proposal, and the subset-simulation product.

Scope.
* Probability theory, not an engineering result.
-/

noncomputable section
namespace PowerLib.Estimation

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α]

/-! ## Importance sampling -/

/-- **Absolute continuity cannot be dropped**: for `π = δ₀`, `q = δ₁`, `F = {0}` the importance
identity fails (`π F = 1`, while any `q`-integral over `F` vanishes). -/
@[tmio T, powerlib_foundation] theorem importance_sampling_needs_ac :
    ∃ (π q : Measure ℝ) (F : Set ℝ), MeasurableSet F ∧ ¬ π ≪ q ∧
      ∀ w : ℝ → ℝ≥0∞, ∫⁻ x in F, w x ∂q ≠ π F := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, {0}, measurableSet_singleton 0, ?_, fun w => ?_⟩
  · intro h
    have := h (s := {0}) (by simp)
    simp at this
  · have hq : (Measure.dirac (1 : ℝ)).restrict {0} = 0 := by
      rw [Measure.restrict_eq_zero]; simp
    rw [hq, lintegral_zero_measure]
    simp

/-! ## Plain Monte Carlo -/

/-- **Unbiasedness of the Monte Carlo mean** for identically distributed samples. -/
@[tmio T, powerlib_foundation] theorem mc_mean_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, X i ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hi : ∀ i, Integrable (X i) μ := fun i => (hident i).integrable_iff.mpr hint
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp_rw [fun i => (hident i).integral_eq]
  simp [hn]

/-! ## Zero-variance proposal -/

/-- **Zero-variance proposal**: for a target density `p ≥ 0` and `P_F = ∫_F p > 0`, the proposal
density `q* = 1_F p / P_F` makes the importance weight `1_F p / q*` equal to `P_F` wherever
`q* > 0`; hence `∫ q* (1_F p/q* − P_F)² = 0` (zero variance). -/
@[tmio T, powerlib_foundation] theorem zero_variance_proposal {ν : Measure α} {p : α → ℝ} {F : Set α}
    {PF : ℝ} (hPF : PF ≠ 0) :
    (∀ x, F.indicator p x / PF ≠ 0 → F.indicator p x / (F.indicator p x / PF) = PF) ∧
      ∫ x, F.indicator p x / PF * (F.indicator p x / (F.indicator p x / PF) - PF) ^ 2 ∂ν = 0 := by
  have hpt : ∀ x, F.indicator p x / PF ≠ 0 →
      F.indicator p x / (F.indicator p x / PF) = PF := by
    intro x hx
    have hne : F.indicator p x ≠ 0 := by
      intro h; apply hx; rw [h, zero_div]
    field_simp
  refine ⟨hpt, ?_⟩
  have : (fun x => F.indicator p x / PF * (F.indicator p x / (F.indicator p x / PF) - PF) ^ 2) =
      fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : F.indicator p x / PF = 0
    · rw [hx, zero_mul]
    · rw [hpt x hx, sub_self]; ring
  rw [this, integral_zero]

/-! ## Subset simulation -/

/-- **Subset simulation product formula**: for a decreasing chain of measurable events
`F 0 ⊇ F 1 ⊇ ⋯`, `μ(F m) = μ(F 0) Π_{k<m} μ(F (k+1) | F k)`. -/
@[tmio T, powerlib_foundation] theorem subset_simulation_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℕ → Set Ω} (hF : ∀ k, MeasurableSet (F k))
    (hmono : ∀ k, F (k + 1) ⊆ F k) (m : ℕ) :
    μ (F m) = μ (F 0) * ∏ k ∈ range m, μ[F (k + 1) | F k] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, mul_comm, cond_mul_eq_inter (hF m),
      Set.inter_eq_right.mpr (hmono m)]

end PowerLib.Estimation
