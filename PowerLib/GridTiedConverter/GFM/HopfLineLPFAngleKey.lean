import PowerLib.GridTiedConverter.GFM.HopfLineLPFAngleLossless

/-! # The Bautin form of the VSM with a power filter on a dynamic line at every operating angle

Model boundary.
* Polynomial algebra only, no model and no behaviour: the reduced factors of Kuznetsov's
  projection formula for the first Lyapunov coefficient of the five-state VSM with a power
  filter on a dynamic R–L line (`Line.VSMLPF`), read in the frame rotated with the operating
  angle (`PowerLib/GridTiedConverter/GFM/HopfLineLPFAnglePattern.lean`), and the key identity of
  their projection. The atoms are `c = ω_c`, `d = D/M`, `N = ν = P_ref/M`, `σ = R/L`, `w = ω₀`
  and the Hopf frequency `O = ω`; the reactive power `K = Q/M` and the gain `g = E²/(M L)` are
  eliminated by the two Hopf relations (`2σcK = (dc − O²)(σ² + w² − O²) − 2σ(d + c)O²`,
  `2σcw g = (dc − O²)((σ² + w² − O²)² + 4σ²O²)`). The lossless line (`σ = 0`) has its own
  atoms `c`, `K = κ`, `N`, `w`, `O` (`d = O²/c` and `g` eliminated).

Source: the projection formula of Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.),
§3.5 and §5.4; the reductions, the factorizations and the Bautin forms were derived with exact
multivariate polynomial arithmetic (python-flint `fmpz_mpoly`: rational elimination of `K` and
`g`, Gaussian divisibility, factorization; untrusted discovery evidence) and every identity is
checked here by `ring`, the key identity split along the powers of `σ`
(`AngleKey.key` from nineteen coefficient identities).
-/
