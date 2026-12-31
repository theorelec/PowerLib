import PowerLib.GridTiedConverter.GFM.HopfLineLPF

/-! # The VSM with a power filter at every operating angle, part ``

Part `` of the proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngle`.

Source: proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngle`; see its header for the
model boundary and the literature.

Results
* `sl_model_hess` — `hess m.field 0 = hess m.g.field m.point`
* `sl_model_third` — `third m.field 0 = third m.g.field m.point`

Scope.
* One proof step of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngle`; the model boundary is stated
  in `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngle`.
-/

noncomputable section
namespace PowerLib.GFM.Line.VSMLPF
open PowerLib.NormalForm.LyapunovCoefficient

namespace Internal

@[tmio M, powerlib_domain] theorem sl_model_hess (m : Model) :
    hess m.field 0 = hess m.g.field m.point := by
  funext k i j
  show iteratedFDeriv ℝ 2 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, hess]

@[tmio M, powerlib_domain] theorem sl_model_third (m : Model) :
    third m.field 0 = third m.g.field m.point := by
  funext k i j l
  show iteratedFDeriv ℝ 3 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, third]

end Internal
end PowerLib.GFM.Line.VSMLPF
