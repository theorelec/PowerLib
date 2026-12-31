import PowerLib.Upstream.Mathlib
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Basic
import PowerLib.Attributes

/-! # Error convergence of reductions, iterations and truncated expansions

A simplified result (reduction, truncation, linearization, averaging, harmonic balance,
discretization) is stated with an *explicit* error statement: a full-order reference, a small
parameter `ε` with an explicit window `(0, ε₀]`, a symbolic constant `C` (a term built from the
statement's parameters, not a numeral picked from one case) and an order `k`. An algorithm without
a closed form is stated with an explicit rate `‖xₙ − x*‖ ≤ C ρⁿ`. From these the consequences are
derived once, generically:

* convergence (`errorBound_tendsto`, `errorBound_uniform_le`, `IterRate.tendsto`);
* the order as an `IsBigOWith` (`errorBound_isBigOWith`), so Mathlib's asymptotics apply;
* composition of reductions (`errorBound_trans`) and lowering of the order
  (`errorBound_mono_order`);
* **stopping**: an explicit index `stopIndex ρ C δ = ⌈log_ρ(δ/C)⌉₊` after which a geometric
  bound is below the tolerance `δ` (`pow_le_of_stopIndex`, `IterRate.le_of_stopIndex`,
  `SeriesRemainder.le_of_stopIndex`): the number of iterations / the truncation order is a
  theorem output, not a chosen numeral;
* **verdict at order `k`**: if `|q(ε) − c εᵏ| ≤ C εᵏ⁺¹` and `C ε < |c|`, then `q(ε)` has the
  sign of `c` (`pos_of_dominant`, `neg_of_dominant`) — the first nonvanishing coefficient decides,
  on an explicit window `ε < |c|/C`;
* **termination of a classification**: for coefficients `κ j p` of a parameter `p`, if `κ k`
  vanishes nowhere on the set `S_k` where `κ₀ … κ_{k−1}` vanish, then `S_{k+1} = ∅`
  (`degenerateSet_succ_eq_empty`) and every parameter is decided by an order `≤ k`
  (`exists_first_nonzero_le`): coefficients of order `> k` are never consulted. Instances:
  `ThreeStateFifthOrder.sr_terminates` (order 4), `TwoStateKappaSix.two_state_terminates`
  (order 6).

Scope.
* Generic mathematics: index types `ι`, seminormed additive groups `E`, real small parameters,
  natural orders `k`; parameters `P` of an arbitrary type for the termination statements.
* No dynamics: an instance supplies the bound (Grönwall, Taylor, contraction, …) and reads these
  consequences (`Averaging.kbm_tendsto`, `Numerics.forwardEuler_errorBound`). The window `ε₀`
  and the constant `C` are data of the statement.
* Where only the asymptotic order is needed, Mathlib's `=O[𝓝[>] 0]` is used directly;
  the explicit bound keeps what the filter statement forgets: the explicit window `ε₀`, the
  constant `C` and an index set `dom ε` that may depend on `ε` (e.g. `[0, L/ε]`). It is stated
  inline, not as a named notion: a notion binding a real variable outside the semantic layer
  is excluded by the library's single-semantics rule.

Source: issue `lonaparte/powerlib-personal#4` (error-convergence discipline);
Mathlib `Asymptotics.IsBigOWith`, `Real.rpow_logb`, `Real.rpow_le_rpow_of_exponent_ge`,
`tendsto_pow_atTop_nhds_zero_of_lt_one`, `squeeze_zero`.

Results.
* `errorBound_const_nonneg`, `errorBound_uniform_le`, `errorBound_tendsto`,
  `errorBound_isBigOWith`, `errorBound_mono_order`, `errorBound_trans`.
* `stopIndex`, `pow_le_of_stopIndex`, `IterRate`, `IterRate.tendsto`, `IterRate.le_of_stopIndex`,
  `SeriesRemainder`, `SeriesRemainder.le_of_stopIndex`.
* `pos_of_dominant`, `neg_of_dominant`.
* `degenerateSet`, `degenerateSet_succ_eq_empty`, `exists_first_nonzero_le`.

Corrections.
None: new foundation.

Family and connection conclusions.
None: real analysis.
-/

noncomputable section
open Filter Topology Set Asymptotics
namespace PowerLib.Asymptotics.ErrorConvergence

section Bound

/-! An explicit error bound of a reduction is stated inline, not as a named notion: `red ε i`
approximates the full-order reference `full ε i` uniformly over the index set `dom ε` (a time
window, a ball, a set of parameters; it may depend on `ε`, e.g. `[0, L/ε]`), for every
`ε ∈ (0, ε₀]`, with the constant `C` and the order `k`:
`∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k`. -/

variable {ι E : Type*} [SeminormedAddCommGroup E]
variable {full mid red : ℝ → ι → E} {dom : ℝ → Set ι} {C C' ε₀ ε₀' : ℝ} {k k' : ℕ}

/-- The constant of an error bound on a nonempty window is nonnegative. -/
@[tmio T, powerlib_foundation] theorem errorBound_const_nonneg (hε₀ : 0 < ε₀)
    (h : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k)
    (hne : (dom ε₀).Nonempty) : 0 ≤ C := by
  obtain ⟨i, hi⟩ := hne
  have := (norm_nonneg _).trans (h ε₀ hε₀ le_rfl i hi)
  exact nonneg_of_mul_nonneg_left this (pow_pos hε₀ k)

/-- **Convergence with an explicit window.** For `k ≥ 1` and a tolerance `δ > 0`, the error is
`≤ δ` for every `ε ∈ (0, min (min ε₀ 1) (δ/(|C| + 1))]`. -/
@[tmio T, powerlib_foundation] theorem errorBound_uniform_le
    (h : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k)
    (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε, 0 < ε → ε ≤ min (min ε₀ 1) (δ / (|C| + 1)) →
      ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ δ := by
  intro ε hε hle i hi
  have hε₀ : ε ≤ ε₀ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / (|C| + 1) := hle.trans (min_le_right _ _)
  have hpow : ε ^ k ≤ ε := by
    calc ε ^ k ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hk
      _ = ε := pow_one ε
  have hC1 : 0 < |C| + 1 := by positivity
  calc ‖red ε i - full ε i‖ ≤ C * ε ^ k := h ε hε hε₀ i hi
    _ ≤ |C| * ε ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ε := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    _ ≤ (|C| + 1) * ε := by nlinarith [abs_nonneg C]
    _ ≤ (|C| + 1) * (δ / (|C| + 1)) := mul_le_mul_of_nonneg_left hεδ hC1.le
    _ = δ := by field_simp

/-- **Convergence as `ε → 0⁺`** along any choice of indices `i ε ∈ dom ε`. -/
@[tmio T, powerlib_foundation] theorem errorBound_tendsto (hε₀ : 0 < ε₀)
    (h : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k)
    (hk : 1 ≤ k) {i : ℝ → ι} (hi : ∀ᶠ ε in 𝓝[>] 0, i ε ∈ dom ε) :
    Tendsto (fun ε => ‖red ε (i ε) - full ε (i ε)‖) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ => C * ε ^ k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => C * ε ^ k) (𝓝 0) (𝓝 (C * 0 ^ k)) :=
      (continuous_const.mul (continuous_pow k)).tendsto 0
    rw [zero_pow (by omega), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT hε₀
  filter_upwards [hw, hi] with ε hε hiε
  exact h ε hε.1 hε.2 _ hiε

/-- **The order as a Mathlib asymptotic statement**: at a fixed index in every window, the error
is `IsBigOWith C` of `εᵏ` as `ε → 0⁺`. -/
@[tmio T, powerlib_foundation] theorem errorBound_isBigOWith (hε₀ : 0 < ε₀)
    (h : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k)
    {i : ι} (hi : ∀ ε, 0 < ε → ε ≤ ε₀ → i ∈ dom ε) :
    IsBigOWith C (𝓝[>] 0) (fun ε => red ε i - full ε i) (fun ε => ε ^ k) := by
  rw [IsBigOWith_def]
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [Real.norm_of_nonneg (pow_nonneg hε.1.le k)]
  exact h ε hε.1 hε.2 i (hi ε hε.1 hε.2)

/-- A bound of order `k` on a window inside `(0, 1]` is a bound of every lower order. -/
@[tmio T, powerlib_foundation] theorem errorBound_mono_order
    (h : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k)
    (hkk : k' ≤ k) (hε₀ : ε₀ ≤ 1) (hC : 0 ≤ C) :
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖red ε i - full ε i‖ ≤ C * ε ^ k' :=
  fun ε hε hle i hi => (h ε hε hle i hi).trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le (hle.trans hε₀) hkk) hC

/-- **Composition of reductions**: `full → mid` with `(C, ε₀)` and `mid → red` with `(C', ε₀')`,
both of order `k`, give `full → red` with `(C + C', min ε₀ ε₀')`. -/
@[tmio T, powerlib_foundation] theorem errorBound_trans
    (h₁ : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i ∈ dom ε, ‖mid ε i - full ε i‖ ≤ C * ε ^ k)
    (h₂ : ∀ ε, 0 < ε → ε ≤ ε₀' → ∀ i ∈ dom ε, ‖red ε i - mid ε i‖ ≤ C' * ε ^ k) :
    ∀ ε, 0 < ε → ε ≤ min ε₀ ε₀' → ∀ i ∈ dom ε,
      ‖red ε i - full ε i‖ ≤ (C + C') * ε ^ k := by
  intro ε hε hle i hi
  have a := h₁ ε hε (hle.trans (min_le_left _ _)) i hi
  have b := h₂ ε hε (hle.trans (min_le_right _ _)) i hi
  calc ‖red ε i - full ε i‖ = ‖(red ε i - mid ε i) + (mid ε i - full ε i)‖ := by
        congr 1; abel
    _ ≤ ‖red ε i - mid ε i‖ + ‖mid ε i - full ε i‖ := norm_add_le _ _
    _ ≤ C' * ε ^ k + C * ε ^ k := add_le_add b a
    _ = (C + C') * ε ^ k := by ring

end Bound

/-! ### Stopping indices -/

/-- The stopping index of a geometric bound `C ρⁿ` for the tolerance `δ`:
`⌈log_ρ (δ / C)⌉₊`. -/
def stopIndex (ρ C δ : ℝ) : ℕ := ⌈Real.logb ρ (δ / C)⌉₊

/-- **Stopping theorem (geometric).** For `0 < ρ < 1`, `C > 0`, `δ > 0`, every
`n ≥ stopIndex ρ C δ` has `C ρⁿ ≤ δ`. -/
@[tmio T, powerlib_foundation] theorem pow_le_of_stopIndex {ρ C δ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : 0 < C) (hδ : 0 < δ) {n : ℕ} (hn : stopIndex ρ C δ ≤ n) :
    C * ρ ^ n ≤ δ := by
  have hlog : Real.logb ρ (δ / C) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : ρ ^ (n : ℝ) ≤ ρ ^ Real.logb ρ (δ / C) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hlog
  rw [Real.rpow_logb hρ hρ1.ne (div_pos hδ hC), Real.rpow_natCast] at h1
  calc C * ρ ^ n ≤ C * (δ / C) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = δ := by field_simp

/-- **An iteration with an explicit rate**: `‖xₙ − x*‖ ≤ C ρⁿ`, `0 ≤ ρ < 1`. -/
structure IterRate {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (lim : E) (C ρ : ℝ) :
    Prop where
  ρ_nonneg : 0 ≤ ρ
  ρ_lt_one : ρ < 1
  bound : ∀ n, ‖x n - lim‖ ≤ C * ρ ^ n

/-- An iteration with a rate converges. -/
@[tmio T, powerlib_foundation] theorem IterRate.tendsto {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {lim : E} {C ρ : ℝ} (h : IterRate x lim C ρ) :
    Tendsto (fun n => ‖x n - lim‖) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => C * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.ρ_nonneg h.ρ_lt_one).const_mul C
  exact squeeze_zero (fun _ => norm_nonneg _) h.bound hl

/-- **Stopping an iteration**: after `stopIndex ρ C δ` steps the error is `≤ δ`. -/
@[tmio T, powerlib_foundation] theorem IterRate.le_of_stopIndex {E : Type*}
    [SeminormedAddCommGroup E] {x : ℕ → E} {lim : E} {C ρ δ : ℝ} (h : IterRate x lim C ρ)
    (hρ : 0 < ρ) (hC : 0 < C) (hδ : 0 < δ) {n : ℕ} (hn : stopIndex ρ C δ ≤ n) :
    ‖x n - lim‖ ≤ δ :=
  (h.bound n).trans (pow_le_of_stopIndex hρ h.ρ_lt_one hC hδ hn)

/-- **A truncated expansion with a symbolic remainder** at a fixed `ε ∈ (0, 1)`: the partial
sums `S k` of the full quantity `S∞` satisfy `‖S∞ − S k‖ ≤ C εᵏ⁺¹` for every order `k`. -/
structure SeriesRemainder {E : Type*} [SeminormedAddCommGroup E] (S : ℕ → E) (Sinf : E)
    (C ε : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_lt_one : ε < 1
  bound : ∀ k, ‖Sinf - S k‖ ≤ C * ε ^ (k + 1)

/-- **Stopping a truncation**: every order `k` with `k + 1 ≥ stopIndex ε C δ` is within `δ`;
no higher order needs to be written out for the tolerance `δ`. -/
@[tmio T, powerlib_foundation] theorem SeriesRemainder.le_of_stopIndex {E : Type*}
    [SeminormedAddCommGroup E] {S : ℕ → E} {Sinf : E} {C ε δ : ℝ}
    (h : SeriesRemainder S Sinf C ε) (hC : 0 < C) (hδ : 0 < δ) {k : ℕ}
    (hk : stopIndex ε C δ ≤ k + 1) : ‖Sinf - S k‖ ≤ δ :=
  (h.bound k).trans (pow_le_of_stopIndex h.ε_pos h.ε_lt_one hC hδ hk)

/-! ### The verdict at the first nonvanishing order -/

/-- **Dominance, positive case.** If `|q(ε) − c εᵏ| ≤ C εᵏ⁺¹`, `ε > 0` and `C ε < c`, then
`q(ε) > 0`. -/
@[tmio T, powerlib_foundation] theorem pos_of_dominant {q c C ε : ℝ} {k : ℕ} (hε : 0 < ε)
    (hR : |q - c * ε ^ k| ≤ C * ε ^ (k + 1)) (hd : C * ε < c) : 0 < q := by
  have hp : 0 < ε ^ k := pow_pos hε k
  have h1 : C * ε ^ (k + 1) < c * ε ^ k := by
    rw [pow_succ]; nlinarith
  have h2 := (abs_le.1 hR).1
  linarith

/-- **Dominance, negative case.** If `|q(ε) − c εᵏ| ≤ C εᵏ⁺¹`, `ε > 0` and `C ε < −c`, then
`q(ε) < 0`. -/
@[tmio T, powerlib_foundation] theorem neg_of_dominant {q c C ε : ℝ} {k : ℕ} (hε : 0 < ε)
    (hR : |q - c * ε ^ k| ≤ C * ε ^ (k + 1)) (hd : C * ε < -c) : q < 0 := by
  have h := pos_of_dominant (q := -q) (c := -c) hε (by
    rw [show -q - -c * ε ^ k = -(q - c * ε ^ k) by ring, abs_neg]; exact hR) hd
  linarith

/-! ### Termination of a classification by orders -/

section Termination

variable {P : Type*} (κ : ℕ → P → ℝ)

/-- The parameters on which the coefficients of order `< k` vanish. -/
def degenerateSet (k : ℕ) : Set P := {p | ∀ j < k, κ j p = 0}

/-- **Termination at order `k`.** If `κ k` vanishes nowhere on `degenerateSet κ k`, the next
degenerate set is empty. -/
@[tmio T, powerlib_foundation] theorem degenerateSet_succ_eq_empty {k : ℕ}
    (h : ∀ p ∈ degenerateSet κ k, κ k p ≠ 0) : degenerateSet κ (k + 1) = ∅ := by
  ext p
  simp only [degenerateSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hp
  exact h p (fun j hj => hp j (Nat.lt_succ_of_lt hj)) (hp k (Nat.lt_succ_self k))

/-- **Every parameter is decided by an order `≤ k`.** Under the termination hypothesis, each `p`
has a first nonvanishing coefficient `κ j p`, `j ≤ k`; coefficients of order `> k` are never the
deciding ones. -/
@[tmio T, powerlib_foundation] theorem exists_first_nonzero_le {k : ℕ}
    (h : ∀ p ∈ degenerateSet κ k, κ k p ≠ 0) (p : P) :
    ∃ j ≤ k, p ∈ degenerateSet κ j ∧ κ j p ≠ 0 := by
  classical
  have hex : ∃ j, κ j p ≠ 0 := by
    by_contra hall
    push Not at hall
    have hp : p ∈ degenerateSet κ (k + 1) := fun j _ => hall j
    rw [degenerateSet_succ_eq_empty κ h] at hp
    exact hp
  refine ⟨Nat.find hex, ?_, fun i hi => ?_, Nat.find_spec hex⟩
  · by_contra hlt
    push Not at hlt
    have hk : κ k p = 0 := by
      have := Nat.find_min hex hlt
      push Not at this
      exact this
    exact h p (fun i hi => by
      have := Nat.find_min hex (hi.trans hlt)
      push Not at this
      exact this) hk
  · have := Nat.find_min hex hi
    push Not at this
    exact this

end Termination

end PowerLib.Asymptotics.ErrorConvergence
