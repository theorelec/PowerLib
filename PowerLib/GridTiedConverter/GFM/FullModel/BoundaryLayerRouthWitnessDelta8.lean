import PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDeltaLow

/-! # The boundary layer decided symbolically: the witness family, part `Delta8`

Part `Delta8` of the proof split of `PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blFamily_fastDelta3` — `Δ₈` of the witness family.

Scope.
* One proof step of `PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
  boundary is stated in `PowerLib.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace PowerLib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open PowerLib.SingularPerturbation (realify)

/-- `Δ₈` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta3 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 3 = t ^ 2 * blR8 t / 12656250 := by
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  simp only [FastLevel.coeffs, Criteria.quinticBilharz8, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Criteria.BilharzPoly.quintic8, Criteria.BilharzPoly.quintic8_0,
    Criteria.BilharzPoly.quintic8_1, Criteria.BilharzPoly.quintic8_2,
    Criteria.BilharzPoly.quintic8_3, Criteria.BilharzPoly.quintic8_4, blR8]
  ring


end PowerLib.GFM.FullModel
