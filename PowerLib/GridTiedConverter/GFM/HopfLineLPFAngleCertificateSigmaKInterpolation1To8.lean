import PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKData
import PowerLib.Dynamics.PolyIdentityField

/-! # Proof part `HopfLineLPFAngleCertificateSigmaKInterpolation1To8`

Part `CertificateSigmaKInterpolation1To8` of the proof split of
`PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agKS1_interpolation` — identity `agKS1 … = …`
* `agKS2_interpolation` — identity `agKS2 … = …`
* `agKS3_interpolation` — identity `agKS3 … = …`
* `agKS4_interpolation` — identity `agKS4 … = …`
* `agKS5_interpolation` — identity `agKS5 … = …`
* `agKS6_interpolation` — identity `agKS6 … = …`
* `agKS7_interpolation` — identity `agKS7 … = …`
* `agKS8_interpolation` — identity `agKS8 … = …`

Scope.
* One proof step of `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace PowerLib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_foundation] theorem agKS1_interpolation (c d N w O : ℝ) :
    agKS1 c d N w O =
      (N * (N + 1) * agKS1 c d 1 w O + N * (N - 1) * agKS1 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS1 c d 0 w O) / 2 := by
  simp only [agKS1]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS2_interpolation (c d N w O : ℝ) :
    agKS2 c d N w O =
      (N * (N + 1) * agKS2 c d 1 w O + N * (N - 1) * agKS2 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS2 c d 0 w O) / 2 := by
  simp only [agKS2]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS3_interpolation (c d N w O : ℝ) :
    agKS3 c d N w O =
      (N * (N + 1) * agKS3 c d 1 w O + N * (N - 1) * agKS3 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS3 c d 0 w O) / 2 := by
  simp only [agKS3]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS4_interpolation (c d N w O : ℝ) :
    agKS4 c d N w O =
      (N * (N + 1) * agKS4 c d 1 w O + N * (N - 1) * agKS4 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS4 c d 0 w O) / 2 := by
  simp only [agKS4]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS5_interpolation (c d N w O : ℝ) :
    agKS5 c d N w O =
      (N * (N + 1) * agKS5 c d 1 w O + N * (N - 1) * agKS5 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS5 c d 0 w O) / 2 := by
  simp only [agKS5]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS6_interpolation (c d N w O : ℝ) :
    agKS6 c d N w O =
      (N * (N + 1) * agKS6 c d 1 w O + N * (N - 1) * agKS6 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS6 c d 0 w O) / 2 := by
  simp only [agKS6]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS7_interpolation (c d N w O : ℝ) :
    agKS7 c d N w O =
      (N * (N + 1) * agKS7 c d 1 w O + N * (N - 1) * agKS7 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS7 c d 0 w O) / 2 := by
  simp only [agKS7]
  poly_field

@[tmio M, powerlib_foundation] theorem agKS8_interpolation (c d N w O : ℝ) :
    agKS8 c d N w O =
      (N * (N + 1) * agKS8 c d 1 w O + N * (N - 1) * agKS8 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS8 c d 0 w O) / 2 := by
  simp only [agKS8]
  poly_field

end Internal

end VSMLPF
end PowerLib.GFM.Line
