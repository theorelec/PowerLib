import PowerLib.Attributes
import PowerLib.Upstream.Mathlib
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PowerLib.PowerSystem.Frequency.LowInertia

/-! # Algebraic identities of droop, VSM and matching control

Every statement here is an algebraic identity, a Laplace-domain relation or a
fundamental-theorem-of-calculus identity; none asserts a stability property of a power system.
The generic static droop law and the energy identity are foundation; the identities of the
power-system frequency models (the inertia conversion, the governor, the multi-unit droop and
its sharing) are parameter identities of those engineering models, domain like
`PowerLib/PowerSystem/Frequency/Aggregation.lean` (Rules §3).

Scope.
Static droop laws, the governor and inertia conversions, multi-unit droop sharing and the
virtual-inertia energy, each as an identity in its parameters and signals; the line-power,
complex-power and matching-control identities are pointers to the modules that hold them.

Family and connection conclusions.
None.  The module has no behavioural content; the model identities are static evidence (M, domain:
`Mvsm_eq_Kd`, `governor_transfer`, `steadyState_frequency`, `proportionalSharing_iff`), the
others foundation (Rules §3).
-/

noncomputable section
namespace PowerLib.GFM
open Complex

/-! ## Inertia conversions -/

/-- `M_vsm = 2H/ω_s`, the electromechanical time constant
`Frequency.LowInertia.electromechanicalTime`, equals `K_d = J ω_s / S_b` when
`H = ½ J ω_s² / S_b`. -/
@[tmio M, powerlib_domain] theorem Mvsm_eq_Kd {J ωs Sb : ℝ} (hω : ωs ≠ 0) (hS : Sb ≠ 0) :
    Frequency.LowInertia.electromechanicalTime (J * ωs ^ 2 / (2 * Sb)) ωs = J * ωs / Sb := by
  unfold Frequency.LowInertia.electromechanicalTime
  field_simp

/-! ## Static droop and sharing -/

/-- Static droop `u = u* − K (y − y*)` has DC gain `Δu/Δy = −K`, i.e. `Δy = −Δu/K`. -/
@[tmio T, powerlib_foundation] theorem droop_deviation {K u ustar y ystar : ℝ} (hK : K ≠ 0)
    (h : u = ustar - K * (y - ystar)) : y - ystar = -(u - ustar) / K := by
  rw [h]; field_simp; ring

/-- Units sharing the same `Δu` split `Δy` inversely to their gains: `Δy_k/Δy_l = K_l/K_k`. -/
@[tmio T, powerlib_foundation] theorem droop_sharing {Kk Kl Δu Δyk Δyl : ℝ} (hk : Kk ≠ 0)
    (hu : Δu ≠ 0) (hyk : Δu = -Kk * Δyk) (hyl : Δu = -Kl * Δyl) : Δyk / Δyl = Kl / Kk := by
  have hyl0 : Δyl ≠ 0 := by rintro rfl; simp at hyl; exact hu hyl
  field_simp
  linarith

/-- Governor: from `T_g s ΔP_m = −ΔP_m − K_R Δω`, `ΔP_m = −K_R/(1 + T_g s) Δω`. -/
@[tmio M, powerlib_domain] theorem governor_transfer {KR Tg : ℝ} {s ΔPm Δω : ℂ}
    (hden : 1 + (Tg : ℂ) * s ≠ 0) (h : (Tg : ℂ) * s * ΔPm = -ΔPm - (KR : ℂ) * Δω) :
    ΔPm = -(KR : ℂ) / (1 + (Tg : ℂ) * s) * Δω := by
  field_simp
  linear_combination h

/-- Multi-unit droop: if `ΔP_k = −K_k Δω` and the units together balance `ΔP_L` with frequency
damping `D_eff Δω`, i.e. `Σ ΔP_k − D_eff Δω = ΔP_L`, then `Δω = −ΔP_L/(Σ K_k + D_eff)`. -/
@[tmio M, powerlib_domain] theorem steadyState_frequency {N : ℕ} (K ΔP : Fin N → ℝ)
    {Δω ΔPL Deff : ℝ}
    (hden : ∑ k, K k + Deff ≠ 0) (hk : ∀ k, ΔP k = -K k * Δω)
    (hbal : ∑ k, ΔP k - Deff * Δω = ΔPL) : Δω = -ΔPL / (∑ k, K k + Deff) := by
  rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.sum_mul] at hbal
  field_simp
  rw [Finset.sum_neg_distrib] at hbal
  linarith

/-- Proportional sharing: with `ΔP_k = −K_k Δω`, `Δω ≠ 0`, the per-rating shares `ΔP_k / S_k`
are all equal iff the gains are proportional to the ratings. -/
@[tmio M, powerlib_domain] theorem proportionalSharing_iff {N : ℕ} (K S ΔP : Fin N → ℝ)
    {Δω : ℝ}
    (hS : ∀ k, S k ≠ 0) (hω : Δω ≠ 0) (hk : ∀ k, ΔP k = -K k * Δω) :
    (∃ ρ, ∀ k, ΔP k / S k = ρ) ↔ ∃ κ, ∀ k, K k = κ * S k := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨-ρ / Δω, fun k => ?_⟩
    have := hρ k
    rw [hk k] at this
    have hSk := hS k
    field_simp at this ⊢
    linarith
  · rintro ⟨κ, hκ⟩
    refine ⟨-κ * Δω, fun k => ?_⟩
    rw [hk k, hκ k]
    field_simp [hS k]

/-! ## Virtual-inertia energy -/

/-- `∫_{t₀}^{t} K_d ω̇ ω = ½ K_d (ω(t)² − ω(t₀)²)` for a `C¹` frequency deviation. -/
@[tmio T, powerlib_foundation] theorem virtualInertia_energy {ω ω' : ℝ → ℝ} (Kd t₀ t : ℝ)
    (hd : ∀ s, HasDerivAt ω (ω' s) s) (hc : Continuous ω') :
    ∫ s in t₀..t, Kd * ω' s * ω s = Kd / 2 * (ω t ^ 2 - ω t₀ ^ 2) := by
  have hcω : Continuous ω := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hF : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt (fun s => Kd / 2 * ω s ^ 2) (Kd * ω' s * ω s) s := by
    intro s _
    have := ((hd s).pow 2).const_mul (Kd / 2)
    convert this using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun s => Kd * ω' s * ω s).intervalIntegrable _ _)]
  ring

end PowerLib.GFM
