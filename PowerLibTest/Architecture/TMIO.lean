import PowerLib.TMIO.ClaimElab
import PowerLib

open PowerLib PowerLib.TMIO OrderDual

-- A new consumer supplies its three relations and nothing else; the generated chain, its
-- explicit formula and its soundness are reused without new order-theoretic proofs.
namespace TMIOConsumers

inductive Sentence
  | safe

inductive Requirement
  | atMost (k : ℕ)

def translation : SetRel Sentence Requirement := {p | p.2 = .atMost 10}

def Meets (n : ℕ) : Requirement → Prop
  | .atMost k => n ≤ k

-- A position sensor reports the position or one above it.
def sensor : SetRel ℕ ℕ := {p | p.2 = p.1 ∨ p.2 = p.1 + 1}

def seed : Seed (Set Sentence) (Set Requirement) (Set ℕ)ᵒᵈ (Set ℕ)ᵒᵈ :=
  relationalSeed translation Meets sensor

@[powerlib_foundation] theorem certified (Φ : Set Sentence) :
    ofDual (generate seed.uTO Φ) = certify sensor (realize Meets (translation.image Φ)) :=
  relationalSeed_whole translation Meets sensor Φ

@[powerlib_foundation] theorem certified_sound {r n : ℕ}
    (hr : r ∈ ofDual (generate seed.uTO {Sentence.safe})) (hn : (n, r) ∈ sensor) : n ≤ 10 :=
  relationalSeed_sound translation Meets sensor (den := fun _ => {n | n ≤ 10})
    (fun φ _ x hx => by
      rw [(connection_proof% mem_realize)] at hx
      exact hx (.atMost 10) ⟨φ, rfl, rfl⟩) hr hn .safe rfl

-- A separately written forward map is the generated one once it is a lower adjoint.
@[powerlib_foundation] theorem forward_unique {l : Set ℕ → Set ℕ}
    (h : GaloisConnection l (preimage (· + 1 : ℕ → ℕ))) : l = Set.image (· + 1) := by
  rw [generate_unique _ h, generate_preimage]

-- A forward map that differs from the generated one is rejected.
@[powerlib_foundation] theorem wrong_forward_rejected :
    ¬ GaloisConnection (fun _ : Set ℕ => (Set.univ : Set ℕ)) (preimage (· + 1 : ℕ → ℕ)) := by
  intro h
  have := (congrFun (generate_unique _ h) ∅).trans (congrFun (generate_preimage _) ∅)
  simp at this

end TMIOConsumers

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- The generator and its standard constructors directly apply Mathlib's Galois-connection API.
  for (consumer, source) in #[
      (`PowerLib.TMIO.generate_unique, `GaloisConnection.l_unique),
      (`PowerLib.TMIO.generate_comp, `GaloisConnection.compose),
      (`PowerLib.TMIO.generate_isLeast, `GaloisConnection.isLeast_l),
      (`PowerLib.TMIO.generate_sSup, `GaloisConnection.l_sSup_eq_sSup_image),
      (`PowerLib.TMIO.generate_satisfaction, `SetRel.gc_leftDual_rightDual),
      (`PowerLib.TMIO.generate_preimage, `Set.image_preimage),
      (`PowerLib.TMIO.generate_kern, `Set.preimage_kernImage),
      (`PowerLib.TMIO.gc_certify, `GaloisConnection.dual),
      (`PowerLib.TMIO.gc_predict, `GaloisConnection.compl)] do
    let info ← getConstInfo consumer
    let some proof := info.value? (allowOpaque := true) |
      throwError "Missing TMIO proof: {consumer}"
    unless proof.getUsedConstants.contains source do
      throwError "TMIO proof did not directly reuse {source}: {consumer}"
    let some entry := PowerLib.Search.describe env source |
      throwError "Upstream theorem absent from discovery: {source}"
    unless entry.moduleName.getRoot == `Mathlib && entry.kind.isNone &&
        PowerLib.Search.eligible env source do
      throwError "Upstream theorem failed provenance or axiom checks: {source}"
  -- Instances and consumers reach their conclusions through the generated structure: exactness and
  -- soundness are comparisons of the chain with the semantics connection, and every family reaches
  -- them through the generic comparison theorems.
  for (consumer, source) in #[
      (`PowerLib.TMIO.generate_inj, `PowerLib.TMIO.generate_le_generate_iff),
      (`PowerLib.Family.chain_eq_semantics_iff, `PowerLib.TMIO.chain_eq_satisfaction_iff),
      (`PowerLib.Family.chain_le_semantics_iff, `PowerLib.TMIO.chain_le_satisfaction_iff),
      (`PowerLib.Family.exact_iff_generate, `PowerLib.Family.generate_chain_singleton),
      (`PowerLib.Family.certifies, `PowerLib.TMIO.relationalSeed_sound),
      (`PowerLib.Family.certified, `PowerLib.TMIO.relationalSeed_whole),
      (`PowerLib.Family.refutes, `PowerLib.TMIO.predict_eq_image),
      (`PowerLib.Family.Exact.comap, `PowerLib.Family.realize_comap),
      (`PowerLib.Family.Exact.extend, `PowerLib.Family.realize_extend_inl),
      (`PowerLib.Passive.RL.chain_eq_semantics, `PowerLib.Family.chain_eq_semantics_iff),
      (`PowerLib.Passive.RL.certified_readings, `PowerLib.Family.certified),
      (`PowerLib.Passive.RL.certified_records, `PowerLib.TMIO.generate_comp),
      (`PowerLib.Passive.RL.predict_reading, `PowerLib.TMIO.predict_eq_image),
      (`PowerLib.Passive.RL.stateSpace_whole, `PowerLib.TMIO.Seed.transport_whole),
      (`PowerLib.Passive.LCL.chain_le_semantics, `PowerLib.Family.chain_le_semantics_iff),
      (`PowerLib.Passive.LCL.exact_hurwitz, `PowerLib.Family.IsLinear.den_hurwitz),
      (`PowerLib.Grid.Interconnection.exactUnder_hurwitz,
        `PowerLib.Family.IsLinear.den_hurwitz),
      (`PowerLib.Grid.Interconnection.portData_not_certified, `PowerLib.TMIO.mem_certify),
      (`PowerLib.Nonlinear.Cubic.chain_eq_semantics, `PowerLib.Family.chain_eq_semantics_iff),
      (`PowerLib.Nonlinear.Polynomial2.chain_le_semantics,
        `PowerLib.Family.chain_le_semantics_iff),
      (`PowerLib.Data.Analysis.generate_distributedEdge,
        `PowerLib.Data.Analysis.distributedEdge_eq_centralEdge),
      (`TMIOConsumers.certified, `PowerLib.TMIO.relationalSeed_whole),
      (`TMIOConsumers.certified_sound, `PowerLib.TMIO.relationalSeed_sound),
      (`TMIOConsumers.forward_unique, `PowerLib.TMIO.generate_unique)] do
    let info ← getConstInfo consumer
    let some proof := info.value? (allowOpaque := true) |
      throwError "Missing TMIO consumer proof: {consumer}"
    unless proof.getUsedConstants.contains source do
      throwError "TMIO consumer did not directly reuse {source}: {consumer}"
  -- The core makes no engineering claim: every TMIO theorem is a foundation theorem and passes
  -- the transitive axiom audit. A family may describe mathematics or an engineering model.
  let mut foundations : Nat := 0
  for name in PowerLib.Registry.theoremNames env do
    unless (`PowerLib.TMIO).isPrefixOf name || (`TMIOConsumers).isPrefixOf name do
      continue
    unless PowerLib.Registry.kindOf? env name == some .foundation do
      throwError "The TMIO core makes a domain claim: {name}"
    foundations := foundations + 1
    for axiomName in PowerLib.Search.declarationAxioms env name do
      unless PowerLib.Search.allowedAxiom axiomName do
        throwError "TMIO theorem used an unapproved axiom: {name}: {axiomName}"
  -- ConnectionAdmission tests metadata preservation using dedicated fixtures. Do not infer
  -- domain from a family/connection or maintain a second classification list here.
  for name in #[`PowerLib.TMIO.generate, `PowerLib.TMIO.realize, `PowerLib.TMIO.Seed,
      `PowerLib.TMIO.relationalSeed, `PowerLib.TMIO.transport, `PowerLib.TMIO.ExactUnder,
      `PowerLib.Family.chain, `PowerLib.Family.semantics, `PowerLib.Family.Exact] do
    unless (PowerLib.Registry.kindOf? env name).isNone do
      throwError "A TMIO definition was classified as a theorem: {name}"
  logInfo m!"POWERLIB_TMIO_OK: {foundations} foundation theorems in the core"

-- Every conclusion is checked independently of its theorem name and module root.
-- These foundation controls test admission; their matrix-only claims are deliberately rejected.
namespace PlacementFixture

open PowerLib LinearSystems

@[powerlib_foundation] theorem offConnection : IsHurwitz !![(-1 : ℝ)] :=
  (Linear.isHurwitz_one_iff (-1)).mpr (by norm_num)

@[powerlib_foundation] theorem phantomFamily (_F : Family Unit Unit 1 0) :
    IsHurwitz !![(-1 : ℝ)] := offConnection

@[powerlib_foundation] theorem irrelevantHypothesis (m : Passive.RL.Impedance)
    (_h : m ∈ Passive.RL.family.den (.flow .lyapunovStable)) :
    IsHurwitz !![(-1 : ℝ)] := offConnection

-- Holds is a semantic alias, not a generated endpoint, even though it belongs to Family.
@[powerlib_foundation] private theorem directHolds (m : Passive.RL.Impedance)
    (h : Passive.RL.family.Holds m (.flow .lyapunovStable)) :
    Passive.RL.family.Holds m (.flow .lyapunovStable) := h

def HiddenHolds (m : Passive.RL.Impedance) : Prop :=
  Passive.RL.family.Holds m (.flow .lyapunovStable)

@[powerlib_foundation] private theorem transitiveHolds (m : Passive.RL.Impedance)
    (h : HiddenHolds m) : HiddenHolds m := h

@[powerlib_foundation] theorem unrelatedConjunct :
    Passive.RL.family.chain = Passive.RL.family.semantics ∧ IsHurwitz !![(-1 : ℝ)] :=
  ⟨Passive.RL.chain_eq_semantics, offConnection⟩

@[powerlib_foundation] theorem conditionPadding :
    IsHurwitz (@ite (Matrix (Fin 1) (Fin 1) ℝ)
      (Passive.RL.family.chain = Passive.RL.family.semantics)
      (Classical.propDecidable _) !![(-1 : ℝ)] !![(-1 : ℝ)]) := by
  simp only [ite_self]
  exact offConnection

-- The side conditions of the grammar are comparisons of numbers, on the characterizing side of an
-- iff only: a static fact on that side, or a numeric conjunct, is not a connection conclusion.
@[powerlib_foundation] theorem staticIff :
    Passive.RL.family.chain = Passive.RL.family.semantics ↔ IsHurwitz !![(-1 : ℝ)] :=
  iff_of_true Passive.RL.chain_eq_semantics offConnection

@[powerlib_foundation] theorem numericConjunct :
    Passive.RL.family.chain = Passive.RL.family.semantics ∧ (1 : ℕ) ≤ 2 :=
  ⟨Passive.RL.chain_eq_semantics, by norm_num⟩

@[powerlib_domain] theorem onConnection :
    connection% (Passive.RL.family.chain = Passive.RL.family.semantics) :=
  Passive.RL.chain_eq_semantics

end PlacementFixture

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let connections ← PowerLib.Knowledge.entriesInEnvironment
  liftTermElabM do
    let ctx ← PowerLib.Architecture.context
    let mut placed : Nat := 0
    -- Check placement from actual typed connections. Semantics checks their complete
    -- behavioural admission; the mandatory package audit also checks every declaration.
    for entry in connections do
      unless ← PowerLib.Architecture.conclusionOnConnection (← getConstInfo entry.name).type do
        throwError "Typed connection lacks a generated endpoint: {entry.name}"
      placed := placed + 1
    if placed == 0 then throwError "The placement audit found no typed connection"
    for name in #[`PlacementFixture.offConnection, `PlacementFixture.phantomFamily,
        `PlacementFixture.irrelevantHypothesis, ``PlacementFixture.directHolds,
        ``PlacementFixture.transitiveHolds, `PlacementFixture.unrelatedConjunct,
        `PlacementFixture.conditionPadding, `PlacementFixture.staticIff,
        `PlacementFixture.numericConjunct] do
      if (← PowerLib.Architecture.rejection ctx (← getConstInfo name).type).isNone then
        throwError "The architecture audit accepted its negative control: {name}"
    if let some reason ← PowerLib.Architecture.rejection ctx
        (← getConstInfo `PlacementFixture.onConnection).type then
      throwError "The architecture audit rejected its positive control: {reason}"
    logInfo m!"POWERLIB_PLACEMENT_OK: {placed} first-party typed connections; 9 negative controls"
