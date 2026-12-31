import PowerLib.Grid.MeasurementPoint
import PowerLib.SpecialFunctions.PhasorPair

/-! # The network lag of the synchronizing power: `p ≈ K δ − K_d δ̇` and `τ_net` (16)

The first-order network expansion behind the lag `p ≈ K_s δ − K_d δ̇`: for a series R–L
link the quasi-static current plus its first-order correction gives the port power
`P₀(δ) − K_d δ̇` with an exact `K_d`, and the lag ratio `τ = K_d/K` that enters the lagged cubic
`s³ + d₂s² + (d₁ − d₀τ)s + d₀`.

Model boundary.
* Series link `Z = R + jX` (base frequency `ω_b`, inductance `X/ω_b`) between the EMF
  `E e^{jδ(t)}` (constant amplitude) and the grid voltage `V` (constant angle), in the frame
  rotating at `ω_b`: `(X/ω_b) i' + Z i = E e^{jδ} − V`. Quasi-static current `i₀ = (E e^{jδ} − V)/Z`
  (`current0`), first-order correction `i₁ = −(X/ω_b) i₀'/Z` (`current1`); terms of second order in
  `d/dt ÷ ω_b` (the residual `(X/ω_b) i₁'`) are excluded. Port power `p = Re(E e^{jδ} ī)`
  (`portPower`).
* Measurement at the PCC (behind `x_up`) and the lag ratio of (16) are derived in
  `NetworkLagPCC.lean`.

Corrections.
* At the port the exact first-order lag is `τ = 2RX²E/(ω_b V |Z|² (X cos δ₀ + R sin δ₀))`; (16)
  gives its first-order term in `R/X`.

Family and connection conclusions.
None: static evidence (first-order network expansion of the port power).
-/

noncomputable section
namespace PowerLib.GFM
namespace NetworkLag
open Complex ComplexConjugate
open SpecialFunctions (imp imp_ne_zero conj_imp)

/-- Quasi-static current `i₀ = (E e^{jδ} − V)/Z`. -/
def current0 (E V R X δ : ℝ) : ℂ := ((E : ℂ) * exp ((δ : ℂ) * I) - V) / imp R X

/-- First-order correction `i₁ = −(X/ω_b) i₀'/Z` along an angle with rate `δ̇`. -/
def current1 (E R X ωb δ δd : ℝ) : ℂ :=
  -((X / ωb : ℝ) : ℂ) * (I * E * exp ((δ : ℂ) * I) * δd / imp R X) / imp R X

/-- Port power `Re(E e^{jδ} conj i)`. -/
def portPower (E δ : ℝ) (i : ℂ) : ℝ := ((E : ℂ) * exp ((δ : ℂ) * I) * conj i).re

/-- `i₀` along a differentiable angle: `i₀' = jE e^{jδ} δ̇/Z`. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_current0 (E V R X : ℝ) {δ : ℝ → ℝ} {δd t : ℝ}
    (hδ : HasDerivAt δ δd t) :
    HasDerivAt (fun t => current0 E V R X (δ t))
      (I * E * exp ((δ t : ℂ) * I) * δd / imp R X) t := by
  have h1 : HasDerivAt (fun t => ((δ t : ℝ) : ℂ) * I) ((δd : ℂ) * I) t :=
    hδ.ofReal_comp.mul_const I
  have h2 := ((h1.cexp.const_mul (E : ℂ)).sub_const (V : ℂ)).div_const (imp R X)
  convert h2 using 1
  · funext t; simp [current0]
  · ring

/-- The first-order step is exact: `Z i₁ + (X/ω_b) i₀' = 0`, so `i₀ + i₁` solves
`(X/ω_b) i' + Z i = E e^{jδ} − V` up to `(X/ω_b) i₁'`, which is second order in `d/dt ÷ ω_b`. -/
@[tmio M, powerlib_domain] theorem firstOrder_step {E R X ωb δ δd : ℝ} (hX : X ≠ 0) :
    imp R X * current1 E R X ωb δ δd +
      ((X / ωb : ℝ) : ℂ) * (I * E * exp ((δ : ℂ) * I) * δd / imp R X) = 0 := by
  have hZ := imp_ne_zero (R := R) hX
  simp only [current1]
  field_simp
  ring

/-- The lag coefficient of the port power, `K_d = 2 R X² E²/(ω_b |Z|⁴)`. -/
def lagCoeff (E R X ωb : ℝ) : ℝ := 2 * R * X ^ 2 * E ^ 2 / (ωb * (R ^ 2 + X ^ 2) ^ 2)

/-- The first-order current contributes `−K_d δ̇` to the port power: `p = P₀(δ) − K_d δ̇`. -/
@[tmio M, powerlib_domain] theorem portPower_current1 (E R X ωb δ δd : ℝ) (hX : X ≠ 0) :
    portPower E δ (current1 E R X ωb δ δd) = -(lagCoeff E R X ωb * δd) := by
  have hZ := imp_ne_zero (R := R) hX
  have hRX : R ^ 2 + X ^ 2 ≠ 0 := by positivity
  have hw : exp ((δ : ℂ) * I) * conj (exp ((δ : ℂ) * I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
  have hZc : conj (imp R X) = (R : ℂ) - X * I := conj_imp R X
  have hZc0 : (R : ℂ) - X * I ≠ 0 := SpecialFunctions.sub_mul_I_ne_zero hX
  have e : (E : ℂ) * exp ((δ : ℂ) * I) * conj (current1 E R X ωb δ δd) =
      ((X / ωb * E ^ 2 * δd : ℝ) : ℂ) * I / ((R : ℂ) - X * I) ^ 2 := by
    simp only [current1, map_div₀, map_mul, map_neg, conj_ofReal, conj_I, hZc]
    rw [show (E : ℂ) * exp ((δ : ℂ) * I) *
        (-((X / ωb : ℝ) : ℂ) * (-I * E * conj (exp ((δ : ℂ) * I)) * δd / ((R : ℂ) - X * I)) /
          ((R : ℂ) - X * I)) =
        ((X / ωb : ℝ) : ℂ) * I * E ^ 2 * δd * (exp ((δ : ℂ) * I) * conj (exp ((δ : ℂ) * I))) /
          ((R : ℂ) - X * I) ^ 2 by field_simp, hw]
    push_cast
    field_simp
  have hsq : ((R : ℂ) - X * I) ^ 2 = ((R ^ 2 - X ^ 2 : ℝ) : ℂ) + ((-2 * R * X : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [portPower, e, hsq, Complex.div_re]
  have hn : Complex.normSq (((R ^ 2 - X ^ 2 : ℝ) : ℂ) + ((-2 * R * X : ℝ) : ℂ) * I) =
      (R ^ 2 + X ^ 2) ^ 2 := by
    rw [Complex.normSq_add_mul_I]; ring
  rw [hn]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im]
  rw [lagCoeff]
  rcases eq_or_ne ωb 0 with h0 | h0
  · simp [h0]
  field_simp
  ring

end NetworkLag
end PowerLib.GFM
