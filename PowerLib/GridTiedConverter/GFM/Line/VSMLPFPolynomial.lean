import PowerLib.GridTiedConverter.GFM.Line.VSM
import PowerLib.GridTiedConverter.GFM.VSMLPFLossy
import PowerLib.Criteria.Routh5

/-! # The VSM with a power filter on a dynamic line: quintic family, filter, fast-line limit

The five-state VSM + power filter (droop + LPF) of
`PowerLib/GridTiedConverter/GFM/Line/Model.lean` linearized at its operating point: its
characteristic polynomial from the `fderiv` Jacobian, its quintic Routh–Hurwitz conditions as the
model family `Line.VSMLPF.family`, the sum and product rules against the reduced three-state
model, and the comparison with the quasi-static (phasor) reduction, the lossy three-state family
`GFM.VSMLPFLossy.family` (`PowerLib/GridTiedConverter/GFM/VSMLPFLossy.lean`): the reduced model can
be stable while the full model is unstable. Then the power filter of the reduced model as a
second time scale: the values of the reduced characteristic cubic at `−ω_c`, `−D/M` and
`−(ω_c + D/M)`, and the location of its real root. Last, the fast-line limit of the four-state
VSM on the line (`Line.VSM.family`): its exact boundary in the damping is `D_line (1 + O(ε²))`.

Model boundary.
* State `(δ, ω, P_f, i_d, i_q) : State 5`, grid dq frame at `ω₀`, export-positive active power,
  the field `Line.VSMLPF.field` (`δ̇ = ω`, `M ω̇ = P_ref − P_f − D ω`, `Ṗ_f = ω_c (P_e − P_f)`,
  `L i̇ = E e^{jδ} − V − (R + jX) i`); its boundary is that of
  `PowerLib/GridTiedConverter/GFM/Line/Model.lean` (constant `E`, R–L line, no inner loops, PLL,
  delay, PWM, LC filter).
* A model `Line.VSMLPF.Model` is a parameter set with a selected angle `δ*`, read at the operating
  point `(δ*, 0, P_ref, i_s(δ*))`; `Q = Q(δ*)`, `K = K(δ*) = P'(δ*)`, `σ = R/L`,
  `ρ = σ² + (X/L)²`. Its quasi-static reduction is the lossy three-state model `GFM.VSMLPFLossy`
  of the same data about the same angle (`VSMLPF.Model.toLossy`); on a lossless line the
  three-state `GFM.VSMLPF` of `PowerLib/GridTiedConverter/GFM/VSMLPF.lean` with `K = K₀ cos δ`.
* The last section reads four-state models `Line.VSM.Model` (field `Line.VSM.field`, boundary of
  `PowerLib/GridTiedConverter/GFM/Line/VSM.lean`) on lines of time scale `ε = 1/ω₀` with `E, V, R`,
  the reactance `X` (hence the power curve, `K`, `Q`) and the set-point fixed: `L = ε X`,
  `ω₀ = 1/ε` (`VSM.Model.atScale`); `ε → 0⁺` only, for `R, X, M > 0`, `E ≠ 0`, `K > 0`.
* Level: local exponential stability / instability of the operating point by linearization
  (Routh–Hurwitz, degrees five and four) and its converse; static evidence on the reduced model
  (filter limits); the first two orders of the four-state boundary (`Asymptotics.IsBigO`); no
  global or transient claim.

Source: the quintic Routh–Hurwitz criterion (`PowerLib/Criteria/Routh5.lean`).

Family and connection conclusions.
* `Line.VSMLPF.family`: static requirements `balanced` (`P(δ*) = P_ref`), `physical`
  (`Network.Physical`, `M, D, ω_c > 0`), `routh` (the quintic Routh–Hurwitz conditions
  `Criteria.QuinticRouth`, Hurwitz determinants `Δ₁, …, Δ₅ > 0`, of the monic characteristic
  polynomial at the operating point) and `destabilizing` (their strict violation
  `Criteria.QuinticRouthViolation`). The local sentences translate into
  `{balanced, physical, routh}`, instability into `{balanced, physical, destabilizing}`, passivity
  into nothing (exact), the remaining sentences into the whole, inconsistent, language
  (`VSMLPF.realize_univ`); `VSMLPF.chain_le_semantics` proves soundness
  (`VSMLPF.mem_den_locallyExponentiallyStable`, `VSMLPF.mem_den_unstable`). Within `physical` the
  local exponential translation is exact (`VSMLPF.exactUnder_locallyExponentiallyStable`,
  converse linearization).
* `VSMLPF.mem_den_locallyExponentiallyStable_iff`: the exact boundary, for a balanced physical
  model: local exponential stability iff `K > 0` and `Δ₂, Δ₃, Δ₄ > 0` (`Δ₁ = a₄ > 0` always,
  `Δ₅ = a₀ Δ₄`). `VSMLPF.mem_den_unstable_of_K_neg`: `K < 0` makes `a₀ = ω_c ρ K/M` negative,
  so the full model is unstable whenever its reduction is a saddle. At the fold `K = 0`
  (`PowerLib/GridTiedConverter/GFM/LineVSMLPFFold.lean`): `VSMLPF.mem_den_unstable_of_fold` and
  `VSMLPF.mem_den_unstable_of_fold_of_ne` (unstable for `a₁ ≠ 0`, `Δ₃ ≠ 0`: a saddle-node);
  off `VSMLPF.Model.FoldDegenerate` every fold point is unstable
  (`VSMLPF.mem_den_unstable_of_fold_of_not_foldDegenerate`,
  `PowerLib/GridTiedConverter/GFM/LineVSMLPFZeroHopf.lean`).
* The phasor model is stable but the full model unstable (connection of `Line.VSMLPF.family` and
  `GFM.VSMLPFLossy.family` through `VSMLPF.Model.toLossy`): every balanced physical model whose
  reduction meets `0 < K < D ω_c + D²/M` and whose quintic conditions are strictly violated
  (`VSMLPF.lossy_stable_full_unstable_of_violation`). On the lossy line
  `E = V = R = L = ω₀ = M = ω_c = 1` at zero load the boundary witnesses `VSMLPF.lowDamping`
  (`D = 1/2`: reduced stable, full unstable with `Δ₄ = −233/8`,
  `VSMLPF.lowDamping_lossy_stable_full_unstable`) and `VSMLPF.highDamping` (`D = 1`: the full model
  stable, `VSMLPF.highDamping_stable`).
* Four-state fast-line limit (in `Line.VSM.family`, `VSM.Model.atScale_mem_den_sandwich`): for a
  balanced physical model with `R > 0` and `K > 0`, on every line of time scale `ε ∈ (0, ε₀)` the
  model is locally exponentially stable for `D ≥ D_line(ε)(1 + C ε²)` and unstable for positive
  `D ≤ D_line(ε)(1 − C ε²)` (its swing reduction is stable for every `D > 0`,
  `Synchronous.Swing.mem_den_locallyExponentiallyStable`).
-/
noncomputable section
namespace PowerLib.GFM.Line
open PowerLib.Dynamics (State)
open Set

namespace VSMLPF

variable (g : VSMLPF)

/-! ## The five-state characteristic polynomial -/

/-- The monic characteristic polynomial of the Jacobian at any state, in product form. -/
@[tmio M, powerlib_domain] theorem det_characteristicMatrix (δ id iq : ℝ) (s : ℂ) :
    (Linear.characteristicMatrix (g.jacobian δ id iq) s).det =
      (s ^ 3 + ((g.D / g.M + g.ωc : ℝ) : ℂ) * s ^ 2 + ((g.D * g.ωc / g.M : ℝ) : ℂ) * s -
          ((g.ωc * g.reactive δ id iq / g.M : ℝ) : ℂ)) *
        (s ^ 2 + ((2 * g.σ : ℝ) : ℂ) * s + (g.ρ : ℂ)) +
          ((g.ωc * g.E ^ 2 * g.X / (g.L ^ 2 * g.M) : ℝ) : ℂ) := by
  simp only [Linear.characteristicMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.submatrix_apply]
  simp [jacobian, Linear.complexify, Fin.succAbove, Fin.lt_def, Network.ρ,
    Network.σ]
  linear_combination ((g.ωc : ℂ) * (g.E : ℂ) ^ 2 * (g.X : ℂ) / ((g.L : ℂ) ^ 2 * (g.M : ℂ))) *
    Complex.sin_sq_add_cos_sq (δ : ℂ)

end VSMLPF

end PowerLib.GFM.Line
