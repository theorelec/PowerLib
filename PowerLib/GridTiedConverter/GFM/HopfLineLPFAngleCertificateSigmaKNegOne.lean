import PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKDeltaNegOne

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaKNegOne`

Part `CertificateSigmaKNegOne` of the proof split of
`PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agK_sigma_neg_one` — `6 * σ * O * angleBautin c d (-1) σ w O = agKPolynomial c d (-1) σ w O`

Scope.
* One proof step of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace PowerLib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agK_sigma_neg_one (c d σ w O : ℝ) :
    6 * σ * O * angleBautin c d (-1) σ w O = agKPolynomial c d (-1) σ w O := by
  have h0 := agK_sigma_zero c d σ w O
  simp only [angleBautin, zero_mul, mul_zero, add_zero] at h0
  rw [angleBautin]
  calc
    6 * σ * O *
        (angleBautin0 c d σ w O + 4 * σ ^ 2 * w * c * angleBautinF c d σ w O * (-1) *
          ((-1) * w * c - (σ ^ 2 + w ^ 2 + O ^ 2) * (c * d - O ^ 2))) =
      6 * σ * O * angleBautin0 c d σ w O +
        24 * σ ^ 3 * O * w * c * angleBautinF c d σ w O *
          (w * c + (σ ^ 2 + w ^ 2 + O ^ 2) * (c * d - O ^ 2)) := by ring
    _ = agKPolynomial c d 0 σ w O +
          (agKPolynomial c d (-1) σ w O - agKPolynomial c d 0 σ w O) := by
      rw [h0, agK_sigma_delta_neg_one]
    _ = agKPolynomial c d (-1) σ w O := by ring

end Internal

end VSMLPF
end PowerLib.GFM.Line
