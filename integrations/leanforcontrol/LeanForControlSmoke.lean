import PowerLib.TMIO.ClaimElab
import PowerLib.Architecture
import PowerLib.Linear.Rational
import PowerLib.LibrarySearch
import PowerLib.Flow.Certificate
import PowerLib.Linear.Realization
import LeanForControl.axioms

open scoped Matrix.Norms.Frobenius

open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`LinearSystems.IsHurwitz.exists_posDef_unique_solution_continuous_lyapunov,
      `hurwitz_linearization_locally_exponentially_stable,
      `unstable_affineLinear_of_eigenvalue_re_pos, `lyapunov_asymptotic_stable,
      `exists_isIntegralCurveOn_Ici,
      `LinearSystems.isControllable_iff_controllabilityMatrix_rank_eq,
      `LinearSystems.IsHurwitz.exists_norm_exp_nat_smul_lt_one] do
    let some entry := PowerLib.Search.describe env name |
      throwError "LeanForControl declaration absent from discovery: {name}"
    unless entry.moduleName.getRoot == `LeanForControl && entry.kind.isNone do
      throwError "Upstream declaration lost its module or was classified locally: {name}"
    unless PowerLib.Search.eligible env name do
      throwError "Axiom-admissible LeanForControl declaration was excluded: {name}"
  let consumers : Array (Name × PowerLib.Registry.TheoremKind) := #[
    (`PowerLib.Linear.locallyExponentiallyStable_of_isHurwitz, .foundation),
    (`PowerLib.Linear.nonempty_certificate_iff, .foundation),
    (`PowerLib.Linear.unstable_of_eigenvalue, .foundation),
    (`PowerLib.Flow.globallyAsymptoticallyStable_of_strictLyapunov, .foundation),
    (`PowerLib.Flow.forwardComplete_of_lipschitzWith, .foundation),
    (`PowerLib.Linear.isObservable_iff_isControllable_transpose, .foundation),
    (`PowerLib.Linear.contractive_block, .foundation)]
  for (name, kind) in consumers do
    let info ← getConstInfo name
    let some proof := info.value? (allowOpaque := true) |
      throwError "Missing upstream consumer proof: {name}"
    unless proof.getUsedConstants.any (fun dependency =>
        match env.getModuleIdxFor? dependency with
        | some index => env.header.moduleNames[index]!.getRoot == `LeanForControl
        | none => false) do
      throwError "Consumer did not directly apply an imported LeanForControl theorem: {name}"
    for ax in PowerLib.Search.declarationAxioms env name do
      unless PowerLib.Search.allowedAxiom ax do
        throwError "Unapproved upstream consumer axiom: {name}: {ax}"
    unless PowerLib.Registry.kindOf? env name == some kind do
      throwError "Upstream consumer has the wrong classification: {name}"
  -- This is an actual proved upstream lemma with a transitive custom-axiom dependency.
  let badName := `exists_strictMono_upper_bound
  let some bad := PowerLib.Search.describe env badName |
    throwError "Missing upstream negative control"
  unless bad.moduleName == `LeanForControl.axioms &&
      bad.axioms.contains `exists_strictMono_upper_bound_global do
    throwError "Negative control did not inherit the real upstream custom axiom"
  if PowerLib.Search.eligible env badName then
    throwError "Upstream custom-axiom consequence entered the admissible index"
  liftTermElabM do
    let info ← getConstInfo badName
    forallTelescope info.type fun _ goal => do
      let raw ← LibrarySearch.libSearchFindDecls goal
      unless raw.any (fun entry => entry.1 == badName) do
        throwError "Negative control did not exercise the standard search index"
      let admitted ← PowerLib.Search.candidates goal
      if admitted.any (fun entry => entry.1 == badName) then
        throwError "Search failed to filter the upstream custom-axiom dependency"
    let badProof ← mkConstWithFreshMVarLevels badName
    unless (← observing? (PowerLib.Search.checkProof badProof)).isNone do
      throwError "Completed-proof audit admitted an upstream custom axiom"
    withLetDecl `borrowed info.type badProof fun borrowed => do
      unless (← observing? (PowerLib.Search.checkProof borrowed)).isNone do
        throwError "A local let hid an upstream custom axiom from the proof audit"
  logInfo "POWERLIB_LEANFORCONTROL_REUSE_OK: 7 direct consumers; custom-axiom rejection"

-- The independent upstream profile also admits engineering conclusions through connections.
@[powerlib_domain] theorem complete_rational_certification {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ)
    (h : LinearSystems.IsHurwitz (PowerLib.Linear.Positive.real A)) :
    connection% (A ∈ PowerLib.TMIO.realize PowerLib.Linear.Rational.Meets
      {PowerLib.Linear.Rational.Requirement.accepted}) := by
  unfold PowerLib.TMIO.Statement
  rw [(connection_proof% PowerLib.TMIO.mem_realize)]
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst q
  exact PowerLib.Linear.Synthesis.accepts_of_isHurwitz h
