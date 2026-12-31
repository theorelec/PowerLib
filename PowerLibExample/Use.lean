import PowerLib.TMIO.ClaimElab
import PowerLib

/-! Public consumers of the library. -/

open PowerLib LinearSystems

-- One semantics: a sentence is read through a family's system map, and the semantics connection
-- generates the denotations. Exactness and soundness compare the translation chain with it.
#check PowerLib.Sentence.Holds
#check PowerLib.Family.semantics
#check PowerLib.Family.chain
#check PowerLib.Family.chain_eq_semantics_iff
#check PowerLib.Family.chain_le_semantics_iff
#print axioms PowerLib.Family.chain_eq_semantics_iff

-- The hub: the attractive sentences and sampled contraction of a linear field are the Hurwitz
-- property.
#check PowerLib.Linear.holds_iff_isHurwitz
#check PowerLib.Linear.sampledContraction_iff_isHurwitz
#print axioms PowerLib.Linear.holds_iff_isHurwitz

-- RL: the translation chain is the semantics connection.
@[powerlib_domain] theorem rl_chain :
    connection% (Passive.RL.family.chain = Passive.RL.family.semantics) :=
  Passive.RL.chain_eq_semantics

-- RL: decay at a rate is exactly a bound on the time constant, read off the faithful chain.
@[powerlib_domain] theorem rl_decay (a : ℝ) (m : Passive.RL.Impedance) :
    connection% (m ∈ Passive.RL.family.den (.flow (.decay a)) ↔ a ≤ m.resistance / m.inductance.val) := by
  unfold PowerLib.TMIO.Statement
  rw [← (Family.chain_eq_semantics_iff.mp Passive.RL.chain_eq_semantics
    (.flow (.decay a)) : Passive.RL.family.Exact _)]
  simp [Passive.RL.family, Passive.RL.translate, Passive.RL.Meets]

-- LCL: pole stability is exact for the attractive sentences and sampled contraction, for every
-- circuit; passivity is sound but not exact for Lyapunov stability; within passive circuits
-- conservation is losslessness.
#check PowerLib.Passive.LCL.exact_hurwitz
#check PowerLib.Passive.LCL.exact_passive
#check PowerLib.Passive.LCL.not_exact_lyapunovStable
#check PowerLib.Passive.LCL.exactUnder_conservative
#check PowerLib.Passive.LCL.not_exact_conservative
#check PowerLib.Passive.LCL.not_exact_unstable
#check PowerLib.Linear.RateMargin
#check PowerLib.Passive.LCL.passive_stable_iff

-- Synthesis: the certificate computed from the submitted parameters places the model in a
-- denotation.
@[powerlib_domain] theorem rl_synthesis (m : Passive.RL.Impedance) (hR : 0 < m.resistance) {P : Flow.Property}
    (hP : P.Attractive) :
    connection% (m ∈ Passive.RL.family.den (.flow P)) := by
  unfold PowerLib.TMIO.Statement
  rw [Passive.RL.family_isLinear.den_hurwitz (Or.inl hP)]
  exact (Passive.RL.synthesize m hR).isHurwitz

@[powerlib_domain] theorem lcl_synthesis (m : Passive.LCL.Circuit) (hp : m.Passive) (hd : m.Damped) :
    connection% (m ∈ Passive.LCL.family.den (.flow .contractive)) := by
  unfold PowerLib.TMIO.Statement
  rw [Passive.LCL.family_isLinear.den_hurwitz (Or.inr rfl)]
  exact (Passive.LCL.synthesize m hp hd).isHurwitz

#check PowerLib.Linear.Synthesis.accepts_iff_isHurwitz
#check PowerLib.Linear.Rational.accepted_eq_den

-- Synthesis inside the kernel: only a rational matrix is submitted; acceptance is a requirement,
-- and the chain carries it to the sentence.
@[powerlib_domain] theorem rational_submission :
    connection% (!![(-1 : ℚ), 10; 0, -1] ∈
    (Linear.Rational.family (n := 2)).den (.flow .globallyExponentiallyStable)) := by
  unfold PowerLib.TMIO.Statement
  rw [← Linear.Rational.exact_hurwitz (P := .globallyExponentiallyStable) (Or.inl trivial)]
  refine Linear.Rational.realize_accepted ?_
  rw [(connection_proof% TMIO.mem_realize)]
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  change Linear.Synthesis.accepts _ = true
  decide +kernel

-- Multi-step goals close automatically from the reviewed rules.
@[powerlib_domain] theorem lcl_automatic (m : Passive.LCL.Circuit) (hp : m.Passive) (hd : m.Damped) :
    connection% (m ∈ Passive.LCL.family.den (.flow .globallyExponentiallyStable)) := by
  unfold PowerLib.TMIO.Statement
  aesop

-- Passivity from stored energy, for every port-Hamiltonian plant.
@[powerlib_domain] theorem portHamiltonian_passive {n p : ℕ} (H : Port.PortHamiltonian n p) :
    connection% (H ∈ Port.PortHamiltonian.family.den .passive) :=
  H.mem_den_passive

-- Interconnection: the impedance criterion is exact relative to component stability; port data
-- cannot certify the closed loop when a component hides a mode, and certify every flow sentence
-- when both components are minimal; closed-loop stability is no product of component
-- requirements.
#check PowerLib.Grid.Interconnection.exactUnder_hurwitz
#check PowerLib.Grid.Interconnection.soundUnder
#check PowerLib.Grid.Interconnection.portData_not_certified
#check PowerLib.Grid.Interconnection.portData_certified
#check PowerLib.Grid.Interconnection.transfer_closedLoop
#check PowerLib.Grid.Interconnection.closedLoop_not_separable
#check PowerLib.Linear.similar_iff_transfer_eq
#check PowerLib.Linear.transfer_certified
#check PowerLib.Linear.Similar.sentence_iff
#check PowerLib.Family.IsLinear.den_similar
#check PowerLib.Linear.exists_minimal_realization
#print axioms PowerLib.Linear.similar_iff_transfer_eq

-- A family supplies three semantic maps; certification, refutation and representation changes
-- are generated.
#check PowerLib.Family
#check PowerLib.Family.certifies
#check PowerLib.Family.refutes
#check PowerLib.Family.Exact.comap
#check PowerLib.Family.Exact.extend

-- A Lyapunov certificate is a quadratic-decay certificate of the affine field.
#check PowerLib.Linear.Certificate.toQuadraticDecay

-- Nonlinear: the cubic family is faithful, its decay rate set by the linear gain; the polynomial
-- family is sound, and cubic damping without a linear part marks where its translations stop being
-- exact.
#check PowerLib.Nonlinear.Cubic.chain_eq_semantics
#check PowerLib.Nonlinear.Polynomial2.chain_le_semantics
#check PowerLib.Nonlinear.Polynomial2.not_exact_asymptotic
#check PowerLib.Nonlinear.Polynomial2.not_exact_exponential
#check PowerLib.Nonlinear.Polynomial2.cascade_certificate_boundary
@[powerlib_domain] theorem cubic_global (n : ℕ) :
    connection% ((⟨1, one_pos⟩ : SpecialFunctions.Positive) ∈
    (Nonlinear.Cubic.family (n := n)).den (.flow .globallyExponentiallyStable)) := by
  unfold PowerLib.TMIO.Statement
  exact Nonlinear.Cubic.mem_den_globallyExponentiallyStable ⟨1, one_pos⟩

-- Wireless power transfer: the coil pair, the efficiency bound of the link and its optimal load,
-- the load-independent output of the double-sided LCC network, the exact damping condition of the
-- coupled resonators and their frequency response, the bifurcation of the zero-phase-angle
-- frequencies and zero-phase-angle frequency tracking.
#check PowerLib.Passive.Coupled.magneticEnergy_pos_iff
#check PowerLib.WPT.Link.efficiency_eq
#check PowerLib.WPT.Link.eta_eq_maxEfficiency_iff
#check PowerLib.WPT.Link.maxEfficiency_eq_fom
#check PowerLib.WPT.ssLink_inputImpedance
#check PowerLib.WPT.LCC.outputCurrent_eq
#check PowerLib.WPT.Resonator.impedanceMatrix_mul_transfer
#check PowerLib.WPT.exists_split_iff
#check PowerLib.WPT.Tracking.exact_locallyExponentiallyStable
#print axioms PowerLib.WPT.Link.eta_eq_maxEfficiency_iff

-- Exact operating envelopes of the resonant link: both bridges and both flux limits (the smallest
-- of the four relaxations dropping one constraint), soft switching with both flux limits, ratings,
-- the DC side, saturation, lossy and detuned links, the efficiency trade-off, flux-limited output,
-- harmonics, a foreign object and the bridge realization of parity–time gain.
#check PowerLib.WPT.EnvelopeLimits.isGreatest_power_envelope
#check PowerLib.WPT.SoftLimits.isGreatest_power_soft
#check PowerLib.WPT.Ratings.isGreatest_ratedPower
#check PowerLib.WPT.DCSide.isGreatest_power
#check PowerLib.WPT.Saturation.isGreatest_power_saturation
#check PowerLib.WPT.LossyLimits.isGreatest_detunedOutputPower
#check PowerLib.WPT.LossyDesign.isGreatest_efficientOutputPower
#check PowerLib.WPT.LossyFlux.isGreatest_secondaryFluxLimit
#check PowerLib.WPT.Harmonics.forall_determinant_pos_iff
#check PowerLib.WPT.ForeignObject.Circuit.inputImpedance_resonant_im_ne_zero_iff
#check PowerLib.WPT.PTGain.outputPower_eq
#print axioms PowerLib.WPT.EnvelopeLimits.isGreatest_power_envelope
#check PowerLib.WPT.LossyEnvelope.isGreatest_outputEnvelope
#check PowerLib.WPT.LossyEnvelope.outputPower_le_dualBound
#check PowerLib.WPT.CoreFlux.isGreatest_power_coreEnvelope
#check PowerLib.WPT.PerfectCoupling.isGreatest_power_perfect
#check PowerLib.WPT.SaturatedWinding.Curve.effInductance_eq_iff
#check PowerLib.WPT.HarmonicTotals.tsum_abs_power_le
#check PowerLib.WPT.DCLink.isLeast_chargeTime
#check PowerLib.WPT.Switching.zvs_iff
#print axioms PowerLib.WPT.LossyEnvelope.isGreatest_outputEnvelope

-- Coupled resonators: a lossy primary damps a lossless secondary, through the coupling alone.
@[powerlib_domain] theorem wpt_lossy_primary (r : WPT.Resonator) (hM : r.coils.M ≠ 0)
    (h₁ : 0 < r.coils.primary.R) :
    connection% (r.ph ∈ Port.PortHamiltonian.family.den (.flow .globallyExponentiallyStable)) := by
  unfold PowerLib.TMIO.Statement
  exact (connection_proof% r.mem_den_iff (P := .globallyExponentiallyStable)
    (Or.inl trivial)).mpr (Or.inr ⟨hM, Or.inl h₁⟩)
