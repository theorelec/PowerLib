import PowerLib.LinearAlgebra.DecentralizedExclusion
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Maximal decentralized specifications for one port

For one port (`1 × 1` loop gains, the DC or single-phase case) a decentralized specification is,
in loop-gain coordinates, a set `C ⊆ ℂ` of admissible per-converter loop gains, scaled by the
budgets. The template of `PowerLib/LinearAlgebra/DecentralizedExclusion.lean` produces sets that
are open, convex, contain `0` and exclude the ray; conversely any such set gives a valid budgeted
specification. The maximal such sets are exactly the open half planes through `−1`,
`H_u = {w : Re(ū (w + 1)) > 0}` with `Re u > 0`: Gershgorin and the DC criterion are `u = 1`,
net damping and rotated passivity are `u ∝ conj(Y_g)` and `u ∝ conj(e^{jφ} Y_g)`, and the
small-gain disc is strictly inside `H_1`. Separately, passivity is exact against the class of
strictly passive grids: a converter with `Re Y < 0` is destabilized by some strictly passive grid
impedance.

Scope.
* Generic complex geometry and `1 × 1` complex matrices at one fixed frequency; no model.

Source: the specification note "分散式阻抗稳定性规范：问题表述与形式化规格" (2026-12-27), §5.3
(proposition S1) and §6.1 (proposition E1); geometric Hahn–Banach separation from Mathlib
(`geometric_hahn_banach_open`); `RayExcluded` and `oneByOne` of
`PowerLib/LinearAlgebra/ForbiddenRay.lean` and `PowerLib/LinearAlgebra/DecentralizedExclusion.lean`.

Results.
* Definitions: `halfPlane u` (`H_u`), `AdmissibleSpec C` (open, convex, contains `0`, every
  element excludes the ray), `MaximalSpec C`.
* `re_star_mul`, `halfPlane_admissible`, `exists_halfPlane_superset` (every admissible set lies
  in some `H_u`; only `−1 ∉ C` is used), `halfPlane_eq_of_subset` (an inclusion of half planes is
  an equality), `maximalSpec_iff` (the maximal admissible sets are exactly the `H_u`, `Re u > 0`).
* `ball_subset_halfPlane_one`, `ball_ne_halfPlane_one`: the small-gain disc is strictly inside
  `H_1`.
* `exists_strictlyPassive_eq_neg_one` (E1): `Re Y < 0` gives `Z_g` with `Re Z_g > 0` and
  `Z_g Y = −1`.
-/

namespace PowerLib.LinearAlgebra

/-- The open half plane through `−1`: `H_u = {w : Re(ū (w + 1)) > 0}`. -/
def halfPlane (u : ℂ) : Set ℂ := {w | 0 < (star u * (w + 1)).re}

/-- An admissible one-port specification in loop-gain coordinates: open, convex, contains `0`,
and every element excludes the forbidden ray. -/
def AdmissibleSpec (C : Set ℂ) : Prop :=
  IsOpen C ∧ Convex ℝ C ∧ (0 : ℂ) ∈ C ∧ ∀ w ∈ C, RayExcluded (oneByOne w)

/-- A maximal admissible specification. -/
def MaximalSpec (C : Set ℂ) : Prop :=
  AdmissibleSpec C ∧ ∀ D, AdmissibleSpec D → C ⊆ D → D = C

@[tmio T, powerlib_foundation] theorem re_star_mul (u z : ℂ) :
    (star u * z).re = u.re * z.re + u.im * z.im := by
  simp [Complex.mul_re]

@[tmio T, powerlib_foundation] theorem halfPlane_admissible {u : ℂ} (hu : 0 < u.re) :
    AdmissibleSpec (halfPlane u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · have : halfPlane u = {w | -u.re < (star u * w).re} := by
      ext w; simp only [halfPlane, Set.mem_ofPred_eq, re_star_mul, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im]
      constructor <;> intro h <;> linarith
    rw [this]
    refine convex_halfSpace_gt ⟨fun a b => ?_, fun c a => ?_⟩ _
    · simp [mul_add]
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul]; ring
  · simp [halfPlane, hu]
  · intro w hw
    rw [rayExcluded_oneByOne_iff]
    rintro r hr rfl
    simp only [halfPlane, Set.mem_ofPred_eq, re_star_mul, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im] at hw
    nlinarith

/-- Every admissible specification lies in some half plane `H_u`, `Re u > 0` (geometric
Hahn–Banach, separating `C` from `−1`). -/
@[tmio T, powerlib_foundation] theorem exists_halfPlane_superset {C : Set ℂ}
    (hC : AdmissibleSpec C) : ∃ u : ℂ, 0 < u.re ∧ C ⊆ halfPlane u := by
  obtain ⟨hO, hCv, h0, hD⟩ := hC
  have hD' : Disjoint C {-1} := by
    rw [Set.disjoint_singleton_right]
    intro h
    exact (rayExcluded_oneByOne_iff _).1 (hD _ h) 1 le_rfl (by simp)
  obtain ⟨f, β, hfC, hfF⟩ := geometric_hahn_banach_open hCv hO (convex_singleton _) hD'
  have hf : ∀ w : ℂ, f w = w.re * f 1 + w.im * f Complex.I := by
    intro w
    have e : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im w).symm
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hβ : 0 < β := by simpa using hfC 0 h0
  have hm1 : β ≤ f (-1) := hfF (-1) rfl
  rw [hf] at hm1
  simp at hm1
  refine ⟨⟨-f 1, -f Complex.I⟩, by simp; linarith, fun a ha => ?_⟩
  have := hfC a ha
  rw [hf] at this
  simp only [halfPlane, Set.mem_ofPred_eq, re_star_mul, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  nlinarith

/-- An inclusion of half planes through `−1` is an equality. -/
@[tmio T, powerlib_foundation] theorem halfPlane_eq_of_subset {u v : ℂ} (hu : 0 < u.re)
    (h : halfPlane u ⊆ halfPlane v) : halfPlane u = halfPlane v := by
  have hpq : ∀ z : ℂ, 0 < (star u * z).re → 0 < (star v * z).re := by
    intro z hz
    have := h (show z - 1 ∈ halfPlane u by simpa [halfPlane] using hz)
    simpa [halfPlane] using this
  have hnu : 0 < (star u * u).re := by
    rw [re_star_mul]; nlinarith [sq_nonneg u.im]
  -- `Re(v̄ · j u) = 0`
  have hq1 : (star v * (Complex.I * u)).re = 0 := by
    by_contra hne
    have key : ∀ t : ℝ, 0 < (star v * u).re + t * (star v * (Complex.I * u)).re := by
      intro t
      have hp : 0 < (star u * (u + (t : ℂ) * (Complex.I * u))).re := by
        have : (star u * ((t : ℂ) * (Complex.I * u))).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [mul_add, Complex.add_re, this, add_zero]; exact hnu
      have := hpq _ hp
      rw [mul_add, Complex.add_re] at this
      have e : (star v * ((t : ℂ) * (Complex.I * u))).re =
          t * (star v * (Complex.I * u)).re := by
        simp [Complex.mul_re, Complex.mul_im]; ring
      linarith
    have := key (-((star v * u).re + 1) / (star v * (Complex.I * u)).re)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have hq0 : 0 < (star v * u).re := hpq u hnu
  -- `κ = v̄ u` is a positive real, so `|u|² Re(v̄ z) = κ Re(ū z)`
  have himκ : (star v * u).im = 0 := by
    simp [Complex.mul_re, Complex.mul_im] at hq1 ⊢; linarith
  have hlin : ∀ z : ℂ,
      (star u * u).re * (star v * z).re = (star v * u).re * (star u * z).re := by
    intro z
    have e : (star u * u) * (star v * z) = (star v * u) * (star u * z) := by ring
    have hre := congrArg Complex.re e
    have himu : (star u * u).im = 0 := by simp [Complex.mul_im]; ring
    simp only [Complex.mul_re (star u * u), Complex.mul_re (star v * u), himu, himκ,
      zero_mul, sub_zero] at hre
    exact hre
  ext w
  simp only [halfPlane, Set.mem_ofPred_eq]
  have := hlin (w + 1)
  constructor
  · intro hw; nlinarith
  · intro hw
    by_contra hneg
    have := not_lt.1 hneg
    nlinarith

/-- **Proposition S1**: the maximal admissible one-port specifications are exactly the half planes
`H_u` through `−1` with `Re u > 0`. -/
@[tmio T, powerlib_foundation] theorem maximalSpec_iff (C : Set ℂ) :
    MaximalSpec C ↔ ∃ u : ℂ, 0 < u.re ∧ C = halfPlane u := by
  constructor
  · rintro ⟨hC, hmax⟩
    obtain ⟨u, hu, hsub⟩ := exists_halfPlane_superset hC
    exact ⟨u, hu, (hmax _ (halfPlane_admissible hu) hsub).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨halfPlane_admissible hu, fun D hD hsub => ?_⟩
    obtain ⟨v, -, hDv⟩ := exists_halfPlane_superset hD
    have := halfPlane_eq_of_subset hu (hsub.trans hDv)
    exact le_antisymm (this ▸ hDv) hsub

/-- The small-gain disc lies in `H_1` (the Gershgorin / DC half plane `Re w > −1`). -/
@[tmio T, powerlib_foundation] theorem ball_subset_halfPlane_one :
    Metric.ball (0 : ℂ) 1 ⊆ halfPlane 1 := by
  intro w hw
  simp only [Metric.mem_ball, dist_zero_right] at hw
  simp only [halfPlane, Set.mem_ofPred_eq, star_one, one_mul, Complex.add_re, Complex.one_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm w)).1]

/-- The inclusion of the small-gain disc in `H_1` is strict. -/
@[tmio T, powerlib_foundation] theorem ball_ne_halfPlane_one :
    Metric.ball (0 : ℂ) 1 ≠ halfPlane 1 := by
  intro h
  have : (2 : ℂ) ∈ halfPlane 1 := by simp [halfPlane]; norm_num
  rw [← h] at this
  simp at this

/-- **Proposition E1**: if `Re Y < 0`, some strictly passive grid impedance `Z_g`
(`Re Z_g > 0`) gives the loop gain `Z_g Y = −1`. -/
@[tmio T, powerlib_foundation] theorem exists_strictlyPassive_eq_neg_one (Y : ℂ)
    (hY : Y.re < 0) : ∃ Zg : ℂ, 0 < Zg.re ∧ Zg * Y = -1 := by
  have hY0 : Y ≠ 0 := by intro h; simp [h] at hY
  refine ⟨-Y⁻¹, ?_, by field_simp⟩
  rw [Complex.neg_re, Complex.inv_re]
  have : Y.re / Complex.normSq Y < 0 := div_neg_of_neg_of_pos hY (Complex.normSq_pos.2 hY0)
  linarith

end PowerLib.LinearAlgebra
