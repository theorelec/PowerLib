import PowerLib.Upstream.Mathlib
import PowerLib.Attributes
import PowerLib.Passive.Dq
import PowerLib.Transform.Planar

/-! # dq impedance algebra of the GFL port

Algebraic model identities of the dq impedances of the GFL port, with a Correction of the
uncorrected load model.

Model boundary.
Single L filter, grid line and shunt load of the GFL port; conventions: IN-positive port current, dq
frame rotating counter-clockwise at the constant speed `ω` with
generator `J = [[0, −1], [1, 0]]` (`Transform.J`), complex 2×2 transfer matrices evaluated at a
fixed Laplace variable `s`.
-/

noncomputable section
namespace PowerLib.GFL.Impedance
open Matrix

/-- `J = [[0, −1], [1, 0]]` over `ℂ`: the complex-symmetric matrix `Transform.complexSymm 0 1`. -/
abbrev Jc : Matrix (Fin 2) (Fin 2) ℂ := Transform.complexSymm 0 1

/-- `G_id = −V_dc Z_oc⁻¹`, `Z_oc` the dq impedance of the filter branch. -/
def Gid (b : Passive.SeriesRLC) (ω Vdc : ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -((Vdc : ℂ) • (b.dqImpedance ω s)⁻¹)

@[tmio M, powerlib_domain] theorem Gid_eq {b : Passive.SeriesRLC} {ω Vdc : ℝ} {s : ℂ}
    (hS : b.S = 0) (h : (b.R + b.L * s) ^ 2 + (ω * b.L : ℂ) ^ 2 ≠ 0) :
    Gid b ω Vdc s =
      -((Vdc : ℂ) / ((b.R + b.L * s) ^ 2 + (ω * b.L) ^ 2)) •
        !![b.R + b.L * s, ω * b.L; -(ω * b.L), b.R + b.L * s] := by
  rw [Gid, Passive.SeriesRLC.dqImpedance_inv_of_noCap hS h, smul_smul, ← neg_smul, div_eq_mul_inv]

/-! ## PLL frame projections -/

/-- Voltage projection system → PLL frame: `ΔV^pll = ΔV − (G ΔV_q) J V₀ = G_v^pll ΔV`. -/
@[tmio T, powerlib_foundation] theorem pllVoltage_proj (V0 dV : Fin 2 → ℂ) (G : ℂ) :
    dV - (G * dV 1) • (Jc *ᵥ V0) = !![1, V0 1 * G; 0, 1 - V0 0 * G] *ᵥ dV := by
  ext k
  fin_cases k <;>
    simp [Jc, Transform.complexSymm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Current (and duty) projection: `ΔI^sys − ΔI^pll = (G ΔV_q) J I₀ = G_i^pll ΔV`. -/
@[tmio T, powerlib_foundation] theorem pllCurrent_proj (I0 dV : Fin 2 → ℂ) (G : ℂ) :
    (G * dV 1) • (Jc *ᵥ I0) = !![0, -(I0 1 * G); 0, I0 0 * G] *ᵥ dV := by
  ext k
  fin_cases k <;>
    simp [Jc, Transform.complexSymm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-! ## Shunt capacitor in the dq frame (Correction) -/

/-- The uncorrected load admittance `(G_l + sC) I` (cross term missing). -/
def YloadNote (load : Passive.ParallelRLC) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  load.admittance s • (1 : Matrix (Fin 2) (Fin 2) ℂ)

@[tmio M, powerlib_domain] theorem noteLoad_ne {load : Passive.ParallelRLC} {ω : ℝ}
    (hΓ : load.Γ = 0) (h : ω * load.C ≠ 0) (s : ℂ) : YloadNote load s ≠ load.dqAdmittance ω s := by
  intro heq
  have := congrFun (congrFun heq 1) 0
  simp [YloadNote, Passive.ParallelRLC.dqAdmittance, Transform.complexSymm, hΓ] at this
  rcases this with h1 | h1 <;> simp [h1] at h

end PowerLib.GFL.Impedance
