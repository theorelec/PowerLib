import PowerLib.GridTiedConverter.GFM.HopfLineLPFSliceY3Components
import PowerLib.Dynamics.PolyIdentityField

/-! # The VSM with a power filter on the zero-current slice, part `Y3CoefficientG0`

Part `Y3CoefficientG0` of the proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`PowerLib.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slY3_coefficient_g0` — identity `slY3TargetG0 … = …`

Scope.
* One proof step of `PowerLib.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `PowerLib.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace PowerLib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
namespace Internal

@[powerlib_foundation] theorem slY3_coefficient_g0 (d c σ w O j : ℂ) :
    slY3TargetG0 d c σ w O j =
      slY3K1 d c σ w O j * slY3RelationH1 d c σ w O +
      slY3K20 d c σ w O j * slY3RelationH2Constant d c σ w O := by
  simp only [slY3TargetG0, slY3K1, slY3RelationH1, slY3K20,
    slY3RelationH2Constant, slS0Constant, sliceVecQ, sliceVecP, slS, slY3r, slY3i,
    slY3CoeffH1, slY3CoeffH2, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
    poly_rfl

end Internal
end VSMLPF
end PowerLib.GFM.Line
