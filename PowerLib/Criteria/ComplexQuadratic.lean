import PowerLib.Criteria.Hurwitz2

/-! # Hurwitz criterion for monic complex quadratics (foundation)

For `p(s) = s² + α s + β` with complex coefficients `α, β`:
all roots satisfy `Re s < 0` iff `Re α > 0` and
`(Re α)² Re β + Re α · Im α · Im β − (Im β)² > 0`.

Scope.
* Static algebra of complex quadratic polynomials; nothing here describes a physical system and
  no model family is defined.

Source: the criterion is the degree-two case of the Hermite–Biehler / Bilharz test for complex
polynomials.
-/

noncomputable section
namespace PowerLib.Criteria

/-- Vieta form of the complex-quadratic Hurwitz discriminant. -/
@[tmio T, powerlib_foundation] theorem vieta_discriminant (s₁ s₂ : ℂ) :
    (-(s₁ + s₂)).re ^ 2 * (s₁ * s₂).re + (-(s₁ + s₂)).re * (-(s₁ + s₂)).im * (s₁ * s₂).im -
        (s₁ * s₂).im ^ 2 =
      s₁.re * s₂.re * ((s₁.re + s₂.re) ^ 2 + (s₁.im - s₂.im) ^ 2) := by
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  ring

/-- Vieta sum: `s` and the partner `−α − s` sum to `−α`. -/
@[tmio T, powerlib_foundation] theorem quadratic_partner_sum (α s : ℂ) :
    α = -(s + (-α - s)) := by
  ring

/-- Vieta product: a root `s` and its partner `−α − s` multiply to `β`. -/
@[tmio T, powerlib_foundation] theorem quadratic_partner_prod {α β s : ℂ}
    (hs : s ^ 2 + α * s + β = 0) : β = s * (-α - s) := by
  linear_combination hs

/-- The second root of a monic quadratic. -/
@[tmio T, powerlib_foundation] theorem quadratic_partner {α β s : ℂ}
    (hs : s ^ 2 + α * s + β = 0) : (-α - s) ^ 2 + α * (-α - s) + β = 0 := by
  linear_combination hs

@[tmio T, powerlib_foundation] private lemma re_neg_of_pair {x₁ x₂ y₁ y₂ : ℝ} (h1 : 0 < -(x₁ + x₂))
    (h2 : 0 < x₁ * x₂ * ((x₁ + x₂) ^ 2 + (y₁ - y₂) ^ 2)) : x₁ < 0 := by
  have hb : 0 < (x₁ + x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    nlinarith [pow_pos h1 2, sq_nonneg (y₁ - y₂)]
  have hx : 0 < x₁ * x₂ := pos_of_mul_pos_left h2 hb.le
  nlinarith

/-- Hurwitz criterion for `s² + α s + β`, both directions. -/
@[tmio T, powerlib_foundation] theorem complexQuadratic_roots_re_neg_iff (α β : ℂ) :
    (∀ s : ℂ, s ^ 2 + α * s + β = 0 → s.re < 0) ↔
      0 < α.re ∧ 0 < α.re ^ 2 * β.re + α.re * α.im * β.im - β.im ^ 2 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) α β)
    obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
    have hs' : s ^ 2 + α * s + β = 0 := by linear_combination hs
    have hα := quadratic_partner_sum α s
    have hβ := quadratic_partner_prod hs'
    have hs₂ := quadratic_partner hs'
    have h₁ := h s hs'
    have h₂ := h _ hs₂
    rw [hα, hβ, vieta_discriminant]
    refine ⟨by simp only [Complex.neg_re, Complex.add_re]; linarith, ?_⟩
    have hp : 0 < s.re * (-α - s).re := mul_pos_of_neg_of_neg h₁ h₂
    have hq : 0 < (s.re + (-α - s).re) ^ 2 + (s.im - (-α - s).im) ^ 2 := by
      have : 0 < -(s.re + (-α - s).re) := by linarith
      nlinarith [pow_pos this 2, sq_nonneg (s.im - (-α - s).im)]
    exact mul_pos hp hq
  · rintro ⟨h1, h2⟩ s hs
    have hα := quadratic_partner_sum α s
    have hβ := quadratic_partner_prod hs
    rw [hα, hβ, vieta_discriminant] at h2
    rw [hα] at h1
    simp only [Complex.neg_re, Complex.add_re] at h1
    exact re_neg_of_pair (y₁ := s.im) (y₂ := (-α - s).im) (by linarith) h2

/-- Real constant term: the criterion reduces to `Re α > 0 ∧ c > 0` for every `Im α`. -/
@[tmio T, powerlib_foundation] theorem complexQuadratic_realConst_roots_re_neg_iff (a b c : ℝ) :
    (∀ s : ℂ, s ^ 2 + (⟨a, b⟩ : ℂ) * s + (c : ℂ) = 0 → s.re < 0) ↔ 0 < a ∧ 0 < c := by
  rw [complexQuadratic_roots_re_neg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨ha, pos_of_mul_pos_right hc (by positivity)⟩
  · rintro ⟨ha, hc⟩
    exact ⟨ha, by positivity⟩

/-- Damping and frequency of a root `λ = −σ + jΩ` (`Ω ≠ 0`) of `λ² + a λ + c` with real `a` and
complex `c`: `σ = a/2 + Im c/(2Ω)` and `Ω² = Re c + σ(σ − a)`. -/
@[tmio T, powerlib_foundation] theorem quadratic_root_damping {a σ Ω : ℝ} {c : ℂ} (hΩ : Ω ≠ 0)
    (h : ((-σ : ℝ) + (Ω : ℂ) * Complex.I) ^ 2 + (a : ℂ) * ((-σ : ℝ) + (Ω : ℂ) * Complex.I) + c =
      0) :
    σ = a / 2 + c.im / (2 * Ω) ∧ Ω ^ 2 = c.re + σ * (σ - a) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at hre him
  constructor
  · field_simp
    linarith
  · linarith

end PowerLib.Criteria
