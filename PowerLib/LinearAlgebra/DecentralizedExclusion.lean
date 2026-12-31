import PowerLib.LinearAlgebra.ForbiddenRay
import PowerLib.Transform.ComplexImpedance

/-! # Decentralized specifications for excluding the forbidden ray

Several converters with admittances `Y_k` share one bus with grid impedance `Z_g`; the loop gain
at one frequency is `L = Z_g Σ_k Y_k`. A decentralized specification is a condition on each
`Y_k` alone, given `Z_g` and a budget `M_k` with `Σ_k M_k ≤ 1`, that makes `L` exclude the ray
`(−∞, −1]` (`RayExcluded`). Every such specification here is one template: a family of
predicates indexed by budgets that adds along sums (superadditivity of a margin) and is monotone
in the budget, plus one global exclusion lemma at the full budget (`rayExcluded_sum_of_budget`).
The methods differ only in the margin and the global lemma: small gain, (rotated) net damping
and general multipliers, Gershgorin in dq and in the modified sequence frame. Classes may change
from frequency to frequency, but all converters must use one class at a given frequency: mixing
the net-damping and small-gain classes fails, while small gain and the identity multiplier mix.

Scope.
* Generic linear algebra at one fixed frequency: complex square matrices over a finite index type
  (dq or sequence ports are `Fin 2`), finitely many converters indexed by a `Finset`; no model,
  no dynamics. Closed-loop stability from exclusion at every frequency (generalized Nyquist) is
  not formalized.

Source: the specification note "分散式阻抗稳定性规范：问题表述与形式化规格" (2026-12-27), §2
(template theorems M, M′), §3 (methods as instances), §4.1 (theorem C), §4.2 (counterexample),
§5.2 (multiplier form), reorganizing Stojanović et al., "Decentralized Impedance Specifications
for Grid-Connected Converters", IEEE JESTPE 2026, DOI 10.1109/JESTPE.2026.3765798, (7), (11),
(12), (15), (19), (20), (27); exclusion lemmas of `PowerLib/LinearAlgebra/ForbiddenRay.lean`;
the sequence frame `Transform.toSeq` of `PowerLib/Transform/ComplexImpedance.lean`.

Results.
* Template: `budget_sum`, `rayExcluded_sum_of_budget` (budgets in any additive monoid with an
  order; no nonemptiness and no sign condition on the budgets), `rayExcluded_sum_of_superadditive`
  (scalar margin, theorem M), `rayExcluded_sum_of_superadditive_vec` (one budget per component,
  theorem M′).
* Instances: `rayExcluded_sum_of_multiplier` (`He(R Z_g Y_k) + M_k He(R) ≻ 0`),
  `rayExcluded_sum_of_passive_grid` (`He(R Y_k) + M_k He(R Y_g) ≻ 0`, matrix budget),
  `rayExcluded_sum_of_norm_lt` (`σ̄(Y_k) < M_k / σ̄(Z_g)`), `gershgorinMargin`,
  `gershgorinMargin_add_le`, `simMap`, `rayExcluded_sum_of_gershgorin` (fixed similarity `S`,
  row budgets), `rayExcluded_sum_of_gershgorin_seq` (modified sequence frame).
* Combination: `rayExcluded_sum_of_bandwise` (one class per frequency, any choice function),
  `rayExcluded_sum_of_norm_lt_or_multiplier` (small gain and identity multiplier mix).
* Refutation: `oneByOne`, `oneByOne_mulVec`, `rayExcluded_oneByOne_iff`,
  `exists_mixed_classes_not_rayExcluded` (two converters, one in the net-damping class and one in
  the small-gain class with budgets `1/2`, each excluding the ray alone, whose sum gives
  `L = −3/2`).
-/

namespace PowerLib.LinearAlgebra
open Matrix

/-! ## The template -/

section Template
variable {ι V B : Type*} [AddCommMonoid V] [AddCommMonoid B]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Budgeted predicates that add along sums give the predicate of the sum at the summed budget. -/
@[tmio T, powerlib_foundation] theorem budget_sum (P : B → V → Prop)
    (hadd : ∀ a b u v, P a u → P b v → P (a + b) (u + v))
    (s : Finset ι) (hs : s.Nonempty) (M : ι → B) (u : ι → V) (h : ∀ k ∈ s, P (M k) (u k)) :
    P (∑ k ∈ s, M k) (∑ k ∈ s, u k) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact hadd _ _ _ _ (h a (by simp)) (ih fun k hk => h k (by simp [hk]))

/-- **Decentralization template**: an additive certificate map `T`, budgeted predicates that add
along sums and are monotone in the budget, and a global lemma at the full budget give exclusion
for the sum whenever each converter meets its own budget. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_budget [LE B] (P : B → V → Prop)
    (hadd : ∀ a b u v, P a u → P b v → P (a + b) (u + v))
    (hmono : ∀ a b v, a ≤ b → P a v → P b v)
    (T : Matrix κ κ ℂ →+ V) (Zg : Matrix κ κ ℂ) (bound : B)
    (G : ∀ Y : Matrix κ κ ℂ, P bound (T Y) → RayExcluded (Zg * Y))
    (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → B) (hM : ∑ k ∈ s, M k ≤ bound)
    (hQ : ∀ k ∈ s, P (M k) (T (Y k))) : RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (rayExcluded_zero (ι := κ))
  apply G
  rw [map_sum]
  exact hmono _ _ _ hM (budget_sum P hadd s hs M (fun k => T (Y k)) hQ)

/-- **Theorem M** (scalar margin): `Φ` superadditive, `c ≥ 0`, global lemma
`Φ(T Y) > −c ⇒ Z_g Y` excludes the ray; each converter `Φ(T Y_k) > −M_k c`, `Σ M_k ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_superadditive (T : Matrix κ κ ℂ →+ V)
    (Φ : V → ℝ) (hΦ : ∀ a b, Φ a + Φ b ≤ Φ (a + b)) (c : ℝ) (hc : 0 ≤ c) (Zg : Matrix κ κ ℂ)
    (G : ∀ Y : Matrix κ κ ℂ, -c < Φ (T Y) → RayExcluded (Zg * Y))
    (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → ℝ) (hM : ∑ k ∈ s, M k ≤ 1)
    (hQ : ∀ k ∈ s, -(M k * c) < Φ (T (Y k))) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_budget (fun t v => -(t * c) < Φ v) ?_ ?_ T Zg 1 ?_ s Y M hM hQ
  · intro a b u v hu hv
    have := hΦ u v
    nlinarith
  · intro a b v hab hv
    nlinarith
  · intro Y hY
    exact G Y (by simpa using hY)

/-- **Theorem M′** (one margin and one budget per component, e.g. per Gershgorin row). -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_superadditive_vec {p : Type*}
    (T : Matrix κ κ ℂ →+ V) (Φ : p → V → ℝ) (hΦ : ∀ i a b, Φ i a + Φ i b ≤ Φ i (a + b))
    (c : p → ℝ) (hc : ∀ i, 0 ≤ c i) (Zg : Matrix κ κ ℂ)
    (G : ∀ Y : Matrix κ κ ℂ, (∀ i, -c i < Φ i (T Y)) → RayExcluded (Zg * Y))
    (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → p → ℝ) (hM : ∀ i, ∑ k ∈ s, M k i ≤ 1)
    (hQ : ∀ k ∈ s, ∀ i, -(M k i * c i) < Φ i (T (Y k))) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_budget (B := p → ℝ) (fun t v => ∀ i, -(t i * c i) < Φ i v) ?_ ?_
    T Zg 1 ?_ s Y M ?_ hQ
  · intro a b u v hu hv i
    have := hΦ i u v
    have := hu i; have := hv i
    simp only [Pi.add_apply]
    nlinarith
  · intro a b v hab hv i
    have := hv i; have := hab i; have := hc i
    nlinarith
  · intro Y hY
    exact G Y (fun i => by simpa using hY i)
  · intro i; simpa [Finset.sum_apply] using hM i

end Template

/-! ## Instances -/

section Instances
variable {ι : Type*} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Multiplier specification**: `He(R) ⪰ 0` and `He(R Z_g Y_k) + M_k He(R) ≻ 0`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_multiplier (R Zg : Matrix κ κ ℂ)
    (hR : PH.PositiveRealAt R) (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → ℝ)
    (hM : ∑ k ∈ s, M k ≤ 1)
    (hQ : ∀ k ∈ s, ∀ x, x ≠ 0 → 0 < formRe (R * (Zg * Y k)) x + M k * formRe R x) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  have hR' := (positiveRealAt_iff_formRe R).1 hR
  refine rayExcluded_sum_of_budget
    (fun t L => ∀ x, x ≠ 0 → 0 < formRe (R * L) x + t * formRe R x)
    ?_ ?_ (AddMonoidHom.mulLeft Zg) Zg 1 ?_ s Y M hM hQ
  · intro a b u v hu hv x hx
    have := hu x hx; have := hv x hx
    simp only [mul_add, formRe_add] at *
    linarith
  · intro a b v hab hv x hx
    have := hv x hx; have := hR' x
    nlinarith
  · intro Y hY
    refine rayExcluded_of_multiplier _ R hR fun x hx => ?_
    have := hY x hx
    simp only [AddMonoidHom.coe_mulLeft, mul_add, mul_one, formRe_add, one_mul] at *
    linarith

/-- **(Rotated) net-damping specification with a matrix budget**: `Y_g Z_g = I`,
`He(R Y_g) ⪰ 0`, and `He(R Y_k) + M_k He(R Y_g) ≻ 0` for each converter. `R = I` is net damping;
`M_k = 0` is passivity of the converter. No positive lower bound on `He(R Y_g)` is needed. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_passive_grid (Zg Yg R : Matrix κ κ ℂ)
    (hinv : Yg * Zg = 1) (hg : PH.PositiveRealAt (R * Yg)) (s : Finset ι)
    (Y : ι → Matrix κ κ ℂ) (M : ι → ℝ) (hM : ∑ k ∈ s, M k ≤ 1)
    (hQ : ∀ k ∈ s, ∀ x, x ≠ 0 → 0 < formRe (R * Y k) x + M k * formRe (R * Yg) x) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_multiplier (R * Yg) Zg hg s Y M hM fun k hk x hx => ?_
  have e : R * Yg * (Zg * Y k) = R * Y k := by
    rw [← mul_assoc, mul_assoc R, hinv, mul_one]
  rw [e]
  exact hQ k hk x hx

open scoped Matrix.Norms.L2Operator in
/-- **Small-gain specification**: `σ̄(Y_k) < M_k / σ̄(Z_g)`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_norm_lt (Zg : Matrix κ κ ℂ)
    (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → ℝ) (hM : ∑ k ∈ s, M k ≤ 1)
    (hQ : ∀ k ∈ s, ‖Y k‖ < M k * ‖Zg‖⁻¹) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_superadditive (AddMonoidHom.id _) (fun Y => -‖Y‖) ?_ ‖Zg‖⁻¹
    (by positivity) Zg ?_ s Y M hM (fun k hk => by simpa using hQ k hk)
  · intro a b; linarith [norm_add_le a b]
  · intro Y hY
    apply rayExcluded_of_norm_mul_lt
    simp only [AddMonoidHom.id_apply] at hY
    rcases (norm_nonneg Zg).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := mul_lt_mul_of_pos_left (neg_lt_neg_iff.1 hY) h0
      rwa [mul_inv_cancel₀ h0.ne'] at this

/-- Gershgorin row margin `Re L_ii − Σ_{j≠i} |L_ij|`. -/
noncomputable def gershgorinMargin (i : κ) (L : Matrix κ κ ℂ) : ℝ :=
  (L i i).re - ∑ j ∈ Finset.univ.erase i, ‖L i j‖

@[tmio T, powerlib_foundation] theorem gershgorinMargin_add_le (i : κ) (A B : Matrix κ κ ℂ) :
    gershgorinMargin i A + gershgorinMargin i B ≤ gershgorinMargin i (A + B) := by
  unfold gershgorinMargin
  have : ∑ j ∈ Finset.univ.erase i, ‖(A + B) i j‖ ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ + ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by simpa using norm_add_le (A i j) (B i j)
  simp only [Matrix.add_apply, Complex.add_re] at this ⊢
  linarith

/-- The additive map `Y ↦ S (Z_g Y) S⁻¹` of a fixed similarity. -/
def simMap (S Zg Sinv : Matrix κ κ ℂ) : Matrix κ κ ℂ →+ Matrix κ κ ℂ where
  toFun Y := S * (Zg * Y) * Sinv
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]

/-- **Gershgorin specification in a fixed frame `S`** (row budgets): `S = I` is the dq frame. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_gershgorin (S Sinv Zg : Matrix κ κ ℂ)
    (hS : Sinv * S = 1) (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → κ → ℝ)
    (hM : ∀ i, ∑ k ∈ s, M k i ≤ 1)
    (hQ : ∀ k ∈ s, ∀ i, -(M k i) < gershgorinMargin i (S * (Zg * Y k) * Sinv)) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_superadditive_vec (simMap S Zg Sinv) gershgorinMargin
    gershgorinMargin_add_le (fun _ => 1) (fun _ => zero_le_one) Zg ?_ s Y M hM
    (fun k hk i => by simpa [simMap] using hQ k hk i)
  intro Y hY
  apply rayExcluded_of_similar _ S Sinv hS
  simpa [simMap, mul_assoc] using rayExcluded_of_gershgorin _ hY

/-- **Gershgorin specification in the modified sequence frame** (`Transform.toSeq`). -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_gershgorin_seq
    (Zg : Matrix (Fin 2) (Fin 2) ℂ) (s : Finset ι) (Y : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (M : ι → Fin 2 → ℝ) (hM : ∀ i, ∑ k ∈ s, M k i ≤ 1)
    (hQ : ∀ k ∈ s, ∀ i, -(M k i) < gershgorinMargin i (Transform.toSeq (Zg * Y k))) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) :=
  rayExcluded_sum_of_gershgorin Transform.seqMatrix Transform.seqMatrixInv Zg
    Transform.seqMatrixInv_mul s Y M hM hQ

open scoped Matrix.Norms.L2Operator in
/-- Small gain and the identity multiplier mix at one frequency: each converter may satisfy
either `σ̄(Z_g Y_k) < M_k` or `He(Z_g Y_k) + M_k I ≻ 0`. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_norm_lt_or_multiplier (Zg : Matrix κ κ ℂ)
    (s : Finset ι) (Y : ι → Matrix κ κ ℂ) (M : ι → ℝ) (hM : ∑ k ∈ s, M k ≤ 1)
    (hQ : ∀ k ∈ s, ‖Zg * Y k‖ < M k ∨
      ∀ x, x ≠ 0 → 0 < formRe (Zg * Y k) x + M k * vecNormSq x) :
    RayExcluded (Zg * ∑ k ∈ s, Y k) := by
  refine rayExcluded_sum_of_multiplier 1 Zg ?_ s Y M hM fun k hk x hx => ?_
  · rw [positiveRealAt_iff_formRe]; intro x; rw [formRe_one]; exact vecNormSq_nonneg x
  · rw [one_mul, formRe_one]
    rcases hQ k hk with h | h
    · exact formRe_add_pos_of_norm_lt _ _ h x hx
    · exact h x hx

end Instances

/-! ## One class per frequency -/

/-- **Theorem C**: at every frequency `ω` some class `θ` (chosen by any function of `ω`) is met by
every converter; then the loop gain excludes the ray at every frequency. -/
@[tmio T, powerlib_foundation] theorem rayExcluded_sum_of_bandwise {Ω Θ ι κ : Type*} [Fintype κ]
    [DecidableEq κ] {V B : Θ → Type*} [∀ θ, AddCommMonoid (V θ)] [∀ θ, AddCommMonoid (B θ)]
    [∀ θ, LE (B θ)] (P : ∀ θ, Ω → B θ → V θ → Prop)
    (hadd : ∀ θ ω a b u v, P θ ω a u → P θ ω b v → P θ ω (a + b) (u + v))
    (hmono : ∀ θ ω a b v, a ≤ b → P θ ω a v → P θ ω b v)
    (T : ∀ θ, Ω → (Matrix κ κ ℂ →+ V θ)) (Zg : Ω → Matrix κ κ ℂ) (bound : ∀ θ, Ω → B θ)
    (G : ∀ θ ω (Y : Matrix κ κ ℂ), P θ ω (bound θ ω) (T θ ω Y) → RayExcluded (Zg ω * Y))
    (s : Finset ι) (Y : Ω → ι → Matrix κ κ ℂ) (M : ∀ θ, Ω → ι → B θ)
    (hM : ∀ θ ω, ∑ k ∈ s, M θ ω k ≤ bound θ ω)
    (hsel : ∀ ω, ∃ θ, ∀ k ∈ s, P θ ω (M θ ω k) (T θ ω (Y ω k))) :
    ∀ ω, RayExcluded (Zg ω * ∑ k ∈ s, Y ω k) := by
  intro ω
  obtain ⟨θ, hθ⟩ := hsel ω
  exact rayExcluded_sum_of_budget (P θ ω) (hadd θ ω) (hmono θ ω) (T θ ω) (Zg ω) (bound θ ω)
    (G θ ω) s (Y ω) (M θ ω) (hM θ ω) hθ

/-! ## Mixing classes at one frequency fails -/

/-- The `1 × 1` matrix `[z]`. -/
def oneByOne (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => z

@[tmio T, powerlib_foundation] theorem oneByOne_mulVec (z : ℂ) (x : Fin 1 → ℂ) :
    oneByOne z *ᵥ x = z • x := by
  ext i; fin_cases i; simp [oneByOne, mulVec, dotProduct]

@[tmio T, powerlib_foundation] theorem rayExcluded_oneByOne_iff (z : ℂ) :
    RayExcluded (oneByOne z) ↔ ∀ r : ℝ, 1 ≤ r → z ≠ -(r : ℂ) := by
  rw [rayExcluded_iff]
  constructor
  · intro h r hr hz
    apply h r hr (fun _ => 1) (by intro h0; simpa using congrFun h0 0)
    rw [oneByOne_mulVec, hz]
  · intro h r hr x hx hzx
    rw [oneByOne_mulVec] at hzx
    have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i; simpa using h0
    have := congrFun hzx 0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact h r hr (mul_right_cancel₀ hx0 this)

/-- **Mixing the net-damping and small-gain classes at one frequency fails**: with a strictly
passive grid (`Y_g Z_g = 1`, `Re Y_g > 0`) and budgets `1/2`, one converter meets the net-damping
specification (`Re Y₁ > −½ Re Y_g`), the other the small-gain specification
(`|Z_g| |Y₂| < ½`), each alone excludes the ray, and the sum gives `L = −3/2`.
Witness: `Z_g = 1/10 + j`, `Y_g = (10 − 100 j)/101`, `Y₁ = (120/101) j`,
`Y₂ = −15/101 + (30/101) j`. -/
@[tmio T, powerlib_foundation] theorem exists_mixed_classes_not_rayExcluded :
    ∃ Zg Yg Y₁ Y₂ : ℂ, Yg * Zg = 1 ∧ 0 < Yg.re ∧ -(1/2 * Yg.re) < Y₁.re ∧
      ‖Zg‖ * ‖Y₂‖ < 1/2 ∧ RayExcluded (oneByOne (Zg * Y₁)) ∧
      RayExcluded (oneByOne (Zg * Y₂)) ∧ Zg * (Y₁ + Y₂) = -3/2 ∧
      ¬ RayExcluded (oneByOne (Zg * (Y₁ + Y₂))) := by
  have hL : ((1:ℂ)/10 + Complex.I) * (120/101 * Complex.I + (-15/101 + 30/101 * Complex.I)) =
      -3/2 := by
    ring_nf; simp [Complex.I_sq]; ring
  refine ⟨1/10 + Complex.I, (10 - 100 * Complex.I) / 101, 120/101 * Complex.I,
    -15/101 + 30/101 * Complex.I, ?_, ?_, ?_, ?_, ?_, ?_, hL, ?_⟩
  · ring_nf; simp [Complex.I_sq]; ring
  · simp
  · simp
  · have h1 : ‖(1:ℂ)/10 + Complex.I‖ ^ 2 * ‖(-15/101 : ℂ) + 30/101 * Complex.I‖ ^ 2 =
        45/404 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((1:ℂ)/10 + Complex.I),
      norm_nonneg ((-15/101 : ℂ) + 30/101 * Complex.I),
      mul_nonneg (norm_nonneg ((1:ℂ)/10 + Complex.I))
        (norm_nonneg ((-15/101 : ℂ) + 30/101 * Complex.I))]
  · rw [rayExcluded_oneByOne_iff]; intro r _ h
    have := congrArg Complex.im h
    simp at this
  · rw [rayExcluded_oneByOne_iff]; intro r _ h
    have := congrArg Complex.im h
    simp at this; norm_num at this
  · rw [rayExcluded_oneByOne_iff, hL]; intro h
    exact h (3/2) (by norm_num) (by push_cast; ring)

end PowerLib.LinearAlgebra
