import PowerLib.Upstream.Mathlib
import PowerLib.Attributes
import PowerLib.PH.PositiveReal
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Excluding the forbidden ray (−∞, −1] from the eigenvalues of a loop gain

A complex square matrix `L` (a loop gain `Z Y` at one frequency) *excludes the forbidden ray* when
no eigenvalue lies on `(−∞, −1]`. This module collects the per-frequency sufficient conditions
used by impedance-based stability specifications and the exactness of the passivity condition.
Every condition is stated through the real part of the complex quadratic form,
`Re xᴴ A x = xᴴ He(A) x` with `He(A) = (A + Aᴴ)/2`, so "He(A) ⪰ 0" is `PH.PositiveRealAt A`
and "He(A) ≻ 0" is `∀ x ≠ 0, 0 < formRe A x`.

Scope.
* Generic linear algebra: complex square matrices over a finite index type, one fixed frequency;
  no model, no dynamics. The step from exclusion at every frequency to closed-loop stability
  (generalized Nyquist) is not formalized here; `det_one_add_ne_zero` only records that exclusion
  makes the return difference `det(1 + L)` nonzero at that frequency.

Source: the specification note "分散式阻抗稳定性规范：问题表述与形式化规格" (2026-12-27), §1.2,
§3.1–§3.4, §5.2, §6.1–§6.2, reorganizing Stojanović et al., "Decentralized Impedance
Specifications for Grid-Connected Converters", IEEE JESTPE 2026, DOI 10.1109/JESTPE.2026.3765798;
Gershgorin discs from Mathlib (`eigenvalue_mem_ball`), the spectral norm from Mathlib's L2
operator norm (`Matrix.l2_opNorm_mulVec`), positive realness at one frequency from
`PowerLib/PH/PositiveReal.lean` (`PH.PositiveRealAt`, `PH.positiveRealAt_iff_re`).

Results.
* Definitions: `formRe` (`Re xᴴ A x`), `vecNormSq` (`Re xᴴ x`), `forbiddenRay`, `RayExcluded`
  (no eigenvalue in `forbiddenRay`), `rayExcluded_iff` (the ray as `−r`, `r ≥ 1`).
* Form algebra: `formRe_add`, `formRe_smul`, `formRe_one`, `vecNormSq_nonneg`, `vecNormSq_pos`,
  `star_dotProduct_self_im`, `positiveRealAt_iff_formRe`.
* Exclusion lemmas: `rayExcluded_zero`; small gain `rayExcluded_of_norm_mul_lt`
  (`σ̄(Z) σ̄(Y) < 1`); Gershgorin `rayExcluded_of_gershgorin`; similarity
  `rayExcluded_of_similar`; multiplier `rayExcluded_of_multiplier` (`He(R) ⪰ 0`,
  `He(R (L + I)) ≻ 0`); (rotated) net damping `rayExcluded_of_passive_grid` (matrix margin,
  only `He(R Y_g) ⪰ 0`) and `rayExcluded_of_net_damping` (scalar margin `ν > 0`).
* Comparison: `formRe_add_pos_of_norm_lt` (`σ̄(L) < t ⇒ He(L) + t I ≻ 0`: small gain implies the
  identity multiplier).
* Star-shaped reduction: `rayExcluded_iff_of_starShaped` (on a set star-shaped about `0` it is
  enough to exclude the eigenvalue `−1`); `det_one_add_ne_zero`.
* Exactness of passivity: `exists_formRe_pos_mulVec_eq` (given `y ≠ 0`, `Re yᴴ z > 0`, a `Z`
  with `He(Z) ≻ 0` and `Z y = z`), `exists_eigen_neg_one_of_formRe_neg`,
  `positiveRealAt_iff_rayExcluded` (`He(Y) ⪰ 0` iff `Z Y` excludes the ray for every `Z` with
  `He(Z) ≻ 0`).
-/

namespace PowerLib.LinearAlgebra
open Matrix

variable {ι : Type*} [Fintype ι]

/-! ## Quadratic forms -/

/-- `Re xᴴ A x`, which equals `xᴴ He(A) x`. -/
noncomputable def formRe (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ A *ᵥ x).re

/-- `Re xᴴ x = ‖x‖²` (Euclidean). -/
noncomputable def vecNormSq (x : ι → ℂ) : ℝ := (star x ⬝ᵥ x).re

/-- The forbidden ray `F = (−∞, −1] ⊆ ℂ`. -/
def forbiddenRay : Set ℂ := {z | z.im = 0 ∧ z.re ≤ -1}

/-- `L` excludes the forbidden ray: no eigenvalue of `L` lies in `F = (−∞, −1]`. -/
def RayExcluded (L : Matrix ι ι ℂ) : Prop :=
  ∀ μ ∈ forbiddenRay, ∀ x : ι → ℂ, x ≠ 0 → L *ᵥ x ≠ μ • x

/-- The ray parametrized by `−r`, `r ≥ 1`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_iff {L : Matrix ι ι ℂ} :
    RayExcluded L ↔ ∀ r : ℝ, 1 ≤ r → ∀ x : ι → ℂ, x ≠ 0 → L *ᵥ x ≠ (-(r : ℂ)) • x := by
  constructor
  · intro h r hr x hx
    exact h _ ⟨by simp, by simp; linarith⟩ x hx
  · rintro h μ ⟨him, hre⟩ x hx
    have : μ = -((-μ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [this]
    exact h _ (by linarith) x hx

open ComplexOrder in
/-- `xᴴ x` is real. -/
@[tmio T, powerlib_foundation] theorem star_dotProduct_self_im (x : ι → ℂ) :
    (star x ⬝ᵥ x).im = 0 :=
  (Complex.le_def.1 (dotProduct_star_self_nonneg x)).2.symm

open ComplexOrder in
@[tmio T, powerlib_foundation] theorem vecNormSq_nonneg (x : ι → ℂ) : 0 ≤ vecNormSq x :=
  (Complex.le_def.1 (dotProduct_star_self_nonneg x)).1

open ComplexOrder in
@[tmio T, powerlib_foundation] theorem vecNormSq_pos {x : ι → ℂ} (hx : x ≠ 0) :
    0 < vecNormSq x :=
  (Complex.lt_def.1 ((dotProduct_star_self_pos_iff (v := x)).2 hx)).1

@[tmio T, powerlib_foundation] theorem formRe_add (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    formRe (A + B) x = formRe A x + formRe B x := by
  simp [formRe, add_mulVec, dotProduct_add]

@[tmio T, powerlib_foundation] theorem formRe_smul (c : ℂ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    formRe (c • A) x = (c * (star x ⬝ᵥ A *ᵥ x)).re := by
  simp [formRe, smul_mulVec, dotProduct_smul]

/-- `He(A) ⪰ 0` in the form of this module. -/
@[tmio T, powerlib_foundation] theorem positiveRealAt_iff_formRe (A : Matrix ι ι ℂ) :
    PH.PositiveRealAt A ↔ ∀ x, 0 ≤ formRe A x :=
  PH.positiveRealAt_iff_re A

/-! ## Exclusion lemmas -/

@[tmio T, powerlib_foundation] theorem rayExcluded_zero : RayExcluded (0 : Matrix ι ι ℂ) := by
  rw [rayExcluded_iff]
  intro r hr x hx h
  rw [zero_mulVec, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · have : r = 0 := by exact_mod_cast neg_eq_zero.1 h
    linarith
  · exact hx h

variable [DecidableEq ι]

@[tmio T, powerlib_foundation] theorem formRe_one (x : ι → ℂ) :
    formRe (1 : Matrix ι ι ℂ) x = vecNormSq x := by
  simp [formRe, vecNormSq]


/-- **Multiplier lemma**: `He(R) ⪰ 0` and `He(R (L + I)) ≻ 0` exclude the ray. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_multiplier (L R : Matrix ι ι ℂ)
    (hR : PH.PositiveRealAt R) (h : ∀ x, x ≠ 0 → 0 < formRe (R * (L + 1)) x) :
    RayExcluded L := by
  rw [positiveRealAt_iff_formRe] at hR
  rw [rayExcluded_iff]
  intro r hr x hx hLx
  have h1 : (L + 1) *ᵥ x = ((1 - r : ℝ) : ℂ) • x := by
    rw [add_mulVec, one_mulVec, hLx]; push_cast
    rw [sub_eq_add_neg, add_smul, one_smul, add_comm]
  have h2 : formRe (R * (L + 1)) x = (1 - r) * formRe R x := by
    simp [formRe, ← mulVec_mulVec, h1, mulVec_smul, dotProduct_smul]
  have := h x hx
  have := hR x
  nlinarith

/-- **Rotated net damping, matrix margin**: with `Y_g Z_g = I`, `He(R Y_g) ⪰ 0` and
`He(R Y) + He(R Y_g) ≻ 0`, the loop gain `Z_g Y` excludes the ray. `R = I` is net damping
(passivity); `R` need not be invertible. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_passive_grid (Zg Yg R Y : Matrix ι ι ℂ)
    (hinv : Yg * Zg = 1) (hg : PH.PositiveRealAt (R * Yg))
    (hY : ∀ x, x ≠ 0 → 0 < formRe (R * Y) x + formRe (R * Yg) x) :
    RayExcluded (Zg * Y) := by
  refine rayExcluded_of_multiplier _ (R * Yg) hg fun x hx => ?_
  have e : R * Yg * (Zg * Y + 1) = R * Y + R * Yg := by
    rw [mul_add, mul_one, ← mul_assoc, mul_assoc R, hinv, mul_one]
  rw [e, formRe_add]
  exact hY x hx

/-- **Rotated net damping, scalar margin** (the form of the specification): `He(R Y_g) ⪰ ν I`
with `ν > 0` and `He(R Y) + ν I ≻ 0`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_net_damping (Zg Yg R Y : Matrix ι ι ℂ)
    (hinv : Yg * Zg = 1) (ν : ℝ) (hν : 0 < ν)
    (hg : ∀ x, ν * vecNormSq x ≤ formRe (R * Yg) x)
    (hY : ∀ x, x ≠ 0 → -ν * vecNormSq x < formRe (R * Y) x) :
    RayExcluded (Zg * Y) := by
  refine rayExcluded_of_passive_grid Zg Yg R Y hinv ?_ fun x hx => ?_
  · rw [positiveRealAt_iff_formRe]
    intro x; have := hg x; have := vecNormSq_nonneg x; nlinarith
  · have := hg x; have := hY x hx; linarith

/-- **Similarity**: if `T L T⁻¹` excludes the ray, so does `L`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_similar (L T Tinv : Matrix ι ι ℂ)
    (hT : Tinv * T = 1) (h : RayExcluded (T * L * Tinv)) : RayExcluded L := by
  rw [rayExcluded_iff] at h ⊢
  intro r hr x hx hLx
  have hTx : T *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have : Tinv *ᵥ (T *ᵥ x) = x := by rw [mulVec_mulVec, hT, one_mulVec]
    rw [← this, h0, mulVec_zero]
  apply h r hr (T *ᵥ x) hTx
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x Tinv T, hT, one_mulVec, hLx,
    mulVec_smul]

/-- **Gershgorin**: `Re L_ii − Σ_{j≠i} |L_ij| > −1` for every row excludes the ray. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_gershgorin (L : Matrix ι ι ℂ)
    (h : ∀ i, -1 < (L i i).re - ∑ j ∈ Finset.univ.erase i, ‖L i j‖) : RayExcluded L := by
  rw [rayExcluded_iff]
  intro r hr x hx hLx
  have hev : Module.End.HasEigenvalue (toLin' L) (-(r : ℂ)) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply, hLx]), hx⟩
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hre : |(-(r : ℂ) - L i i).re| ≤ ‖-(r : ℂ) - L i i‖ := Complex.abs_re_le_norm _
  have := h i
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
  linarith [abs_le.1 (le_trans hre hi)]

/-! ## Small gain (spectral norm = Mathlib's L2 operator norm) -/

section SmallGain
open scoped Matrix.Norms.L2Operator

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem vecNormSq_eq_norm_sq (x : ι → ℂ) :
    vecNormSq x = ‖(EuclideanSpace.equiv ι ℂ).symm x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((EuclideanSpace.equiv ι ℂ).symm x)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have h' : (x ⬝ᵥ star x).re = ‖(EuclideanSpace.equiv ι ℂ).symm x‖ ^ 2 := by
    have := congrArg Complex.re h
    rw [← RCLike.ofReal_pow] at this
    exact this.trans (Complex.ofReal_re _)
  rw [vecNormSq, dotProduct_comm, h']

/-- **Small gain**: `σ̄(Z_g) σ̄(Y) < 1` excludes the ray. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_of_norm_mul_lt (Zg Y : Matrix ι ι ℂ)
    (h : ‖Zg‖ * ‖Y‖ < 1) : RayExcluded (Zg * Y) := by
  rw [rayExcluded_iff]
  intro r hr x hx hLx
  have h1 := Matrix.l2_opNorm_mulVec (Zg * Y) ((EuclideanSpace.equiv ι ℂ).symm x)
  have h2 := Matrix.l2_opNorm_mul Zg Y
  have hxe : 0 < ‖(EuclideanSpace.equiv ι ℂ).symm x‖ := by
    rw [norm_pos_iff]; intro h0; apply hx
    simpa using congrArg (EuclideanSpace.equiv ι ℂ) h0
  have : ((EuclideanSpace.equiv ι ℂ).symm x).ofLp = x := rfl
  rw [this, hLx, map_smul, norm_smul] at h1
  have hr' : ‖(-(r : ℂ))‖ = r := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hr'] at h1
  have h3 := mul_le_mul_of_nonneg_right h2 hxe.le
  nlinarith [norm_nonneg (Zg * Y)]

/-- Small gain implies the identity multiplier: `σ̄(L) < t ⇒ He(L) + t I ≻ 0`. -/
@[tmio T, powerlib_foundation] theorem formRe_add_pos_of_norm_lt (L : Matrix ι ι ℂ) (t : ℝ)
    (h : ‖L‖ < t) : ∀ x, x ≠ 0 → 0 < formRe L x + t * vecNormSq x := by
  intro x hx
  set e := (EuclideanSpace.equiv ι ℂ).symm with he
  have h1 := Matrix.l2_opNorm_mulVec L (e x)
  rw [← he] at h1
  have hin := norm_inner_le_norm (𝕜 := ℂ) (e x) (e (L *ᵥ x))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
  have hq : |formRe L x| ≤ ‖e x‖ * ‖e (L *ᵥ x)‖ := by
    have hre := Complex.abs_re_le_norm (star x ⬝ᵥ L *ᵥ x)
    change |(star x ⬝ᵥ L *ᵥ x).re| ≤ _
    have : (e (L *ᵥ x)).ofLp ⬝ᵥ star (e x).ofLp = star x ⬝ᵥ L *ᵥ x := dotProduct_comm _ _
    rw [this] at hin
    linarith
  have hxe : 0 < ‖e x‖ := by
    rw [norm_pos_iff]; intro h0; apply hx
    simpa [e] using congrArg (EuclideanSpace.equiv ι ℂ) h0
  have hn := vecNormSq_eq_norm_sq x
  rw [← he] at hn
  have : (e x).ofLp = x := rfl
  rw [this] at h1
  have := (abs_le.1 hq).1
  have h4 := mul_le_mul_of_nonneg_left h1 hxe.le
  have h5 := mul_pos (sub_pos.2 h) (mul_pos hxe hxe)
  nlinarith [norm_nonneg L, norm_nonneg (e (L *ᵥ x))]

end SmallGain

/-! ## Star-shaped reduction -/

omit [DecidableEq ι] in
/-- On a set of loop gains star-shaped about `0`, excluding the whole ray is the same as
excluding the eigenvalue `−1`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_iff_of_starShaped (C : Set (Matrix ι ι ℂ))
    (h : ∀ L ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) • L ∈ C) :
    (∀ L ∈ C, RayExcluded L) ↔ (∀ L ∈ C, ∀ x : ι → ℂ, x ≠ 0 → L *ᵥ x ≠ -x) := by
  simp_rw [rayExcluded_iff]
  constructor
  · intro H L hL x hx hLx
    exact H L hL 1 le_rfl x hx (by simpa using hLx)
  · intro H L hL r hr x hx hLx
    have hr0 : (0 : ℝ) < r := by linarith
    apply H _ (h L hL r⁻¹ (inv_nonneg.2 hr0.le) (inv_le_one_of_one_le₀ hr)) x hx
    rw [smul_mulVec, hLx, smul_smul]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp [inv_mul_cancel₀ hr']

/-- Exclusion makes the return difference `det(1 + L)` nonzero. -/
@[tmio T, powerlib_foundation] theorem det_one_add_ne_zero {L : Matrix ι ι ℂ}
    (h : RayExcluded L) : (1 + L).det ≠ 0 := by
  rw [rayExcluded_iff] at h
  intro h0
  obtain ⟨x, hx, hLx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply h 1 le_rfl x hx
  rw [add_mulVec, one_mulVec, add_eq_zero_iff_neg_eq] at hLx
  simp [← hLx]

/-! ## Exactness of passivity -/

/-- Given `y ≠ 0` and `Re yᴴ z > 0`, there is `Z` with `He(Z) ≻ 0` and `Z y = z`:
`Z = β I + (w yᴴ − y wᴴ)/(yᴴ y)` with `β = yᴴ z / yᴴ y` and `w = z − β y`. -/
@[tmio T, powerlib_foundation] theorem exists_formRe_pos_mulVec_eq (y z : ι → ℂ) (hy : y ≠ 0)
    (h : 0 < (star y ⬝ᵥ z).re) :
    ∃ Z : Matrix ι ι ℂ, (∀ v, v ≠ 0 → 0 < formRe Z v) ∧ Z *ᵥ y = z := by
  set n : ℂ := star y ⬝ᵥ y with hn_def
  have hn_re : 0 < n.re := vecNormSq_pos hy
  have hn_im : n.im = 0 := star_dotProduct_self_im y
  have hn : n ≠ 0 := by intro h0; simp [h0] at hn_re
  set β : ℂ := (star y ⬝ᵥ z) / n with hβ
  set w : ι → ℂ := z - β • y with hw_def
  have hw : star y ⬝ᵥ w = 0 := by
    rw [hw_def, dotProduct_sub, dotProduct_smul, smul_eq_mul, hβ, ← hn_def,
      div_mul_cancel₀ _ hn, sub_self]
  have hw' : star w ⬝ᵥ y = 0 := by
    rw [star_dotProduct, hw, star_zero]
  set S : Matrix ι ι ℂ := vecMulVec w (star y) - vecMulVec y (star w) with hS
  refine ⟨β • 1 + n⁻¹ • S, ?_, ?_⟩
  · intro v hv
    rw [formRe_add]
    have h1 : formRe (β • (1 : Matrix ι ι ℂ)) v = β.re * vecNormSq v := by
      rw [formRe_smul, one_mulVec, Complex.mul_re, star_dotProduct_self_im, mul_zero,
        sub_zero]; rfl
    have h2 : formRe (n⁻¹ • S) v = 0 := by
      rw [formRe_smul]
      have hSv : star v ⬝ᵥ S *ᵥ v =
          star (star v ⬝ᵥ y) * (star v ⬝ᵥ w) - star (star v ⬝ᵥ w) * (star v ⬝ᵥ y) := by
        rw [hS, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_sub]
        rw [op_smul_eq_smul, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        rw [star_dotProduct y v, star_dotProduct w v]
      rw [hSv]
      have hinv_im : (n⁻¹).im = 0 := by simp [Complex.inv_im, hn_im]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, hinv_im, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, h2, add_zero]
    have hβre : 0 < β.re := by
      rw [hβ, Complex.div_re, hn_im, mul_zero, zero_div, add_zero]
      have : 0 < Complex.normSq n := Complex.normSq_pos.2 hn
      positivity
    exact mul_pos hβre (vecNormSq_pos hv)
  · rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hS, sub_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, hw']
    rw [op_smul_eq_smul, op_smul_eq_smul, zero_smul, sub_zero, ← hn_def, smul_smul,
      inv_mul_cancel₀ hn, one_smul, hw_def]
    abel

/-- If `He(Y)` is not positive semidefinite, some `Z` with `He(Z) ≻ 0` gives `Z Y` the
eigenvalue `−1`. -/
@[tmio T, powerlib_foundation] theorem exists_eigen_neg_one_of_formRe_neg (Y : Matrix ι ι ℂ)
    (x : ι → ℂ) (hx : formRe Y x < 0) :
    ∃ Z : Matrix ι ι ℂ, (∀ v, v ≠ 0 → 0 < formRe Z v) ∧ x ≠ 0 ∧ (Z * Y) *ᵥ x = -x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp [formRe] at hx
  have hy : Y *ᵥ x ≠ 0 := by intro h0; simp [formRe, h0] at hx
  have hpos : 0 < (star (Y *ᵥ x) ⬝ᵥ (-x)).re := by
    rw [dotProduct_neg, Complex.neg_re, star_dotProduct, Complex.star_def, Complex.conj_re]
    exact neg_pos.2 hx
  obtain ⟨Z, hZ, hZy⟩ := exists_formRe_pos_mulVec_eq (Y *ᵥ x) (-x) hy hpos
  exact ⟨Z, hZ, hx0, by rw [← mulVec_mulVec, hZy]⟩

/-- **Exactness of passivity at one frequency**: `He(Y) ⪰ 0` exactly when `Z Y` excludes the
ray for every `Z` with `He(Z) ≻ 0` (every strictly passive grid impedance). -/
@[tmio T, powerlib_foundation] theorem positiveRealAt_iff_rayExcluded (Y : Matrix ι ι ℂ) :
    PH.PositiveRealAt Y ↔
      ∀ Z : Matrix ι ι ℂ, (∀ v, v ≠ 0 → 0 < formRe Z v) → RayExcluded (Z * Y) := by
  rw [positiveRealAt_iff_formRe]
  simp_rw [rayExcluded_iff]
  constructor
  · intro hY Z hZ r hr x hx hZY
    have hy : Y *ᵥ x ≠ 0 := by
      intro h0
      rw [← mulVec_mulVec, h0, mulVec_zero, eq_comm, smul_eq_zero] at hZY
      rcases hZY with h | h
      · have : r = 0 := by exact_mod_cast neg_eq_zero.1 h
        linarith
      · exact hx h
    have h1 := hZ _ hy
    have h2 : formRe Z (Y *ᵥ x) = -r * formRe Y x := by
      unfold formRe
      rw [mulVec_mulVec, hZY, dotProduct_smul, smul_eq_mul, star_dotProduct,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp
    have := hY x
    nlinarith
  · intro H x
    by_contra hneg
    obtain ⟨Z, hZ, hx0, hZY⟩ := exists_eigen_neg_one_of_formRe_neg Y x (not_le.1 hneg)
    exact H Z hZ 1 le_rfl x hx0 (by rw [hZY]; simp)

end PowerLib.LinearAlgebra
