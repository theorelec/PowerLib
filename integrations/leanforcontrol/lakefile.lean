import Lake
open Lake DSL System Lean

package powerlib_leanforcontrol where
  packagesDir := "../../.lake/packages"
  version := v!"0.1.0"
  license := "Apache-2.0"
  licenseFiles := #["../../LICENSE", "../../NOTICE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
require LeanForControl from git "https://github.com/theorelec/ControlLib.git" @ "5d24bf0005456dde79eca4d0d89fe1642607ac81"

@[default_target]
lean_lib PowerLibUpstream where
  srcDir := "../.."
  roots := #[
    `PowerLib.Upstream.Mathlib, `PowerLib.Upstream.LeanForControl, `PowerLib.LibrarySearch,
    `PowerLib.Flow.Certificate, `PowerLib.Linear.Certificate, `PowerLib.Linear.Realization]
  globs := #[
    .one `PowerLib.Upstream.Mathlib,
    .one `PowerLib.Upstream.LeanForControl,
    .one `PowerLib.Architecture,
    .one `PowerLib.Attributes,
    .one `PowerLib.Criteria.Hurwitz,
    .one `PowerLib.Criteria.Lyapunov,
    .one `PowerLib.Dynamics.Calculus,
    .one `PowerLib.Dynamics.ConverseLinearization,
    .one `PowerLib.Dynamics.Linearization,
    .one `PowerLib.Dynamics.Locality,
    .one `PowerLib.Dynamics.Shift,
    .one `PowerLib.Dynamics.SpaceTime,
    .one `PowerLib.Dynamics.State,
    .one `PowerLib.Dynamics.Transport,
    .one `PowerLib.Family.Basic,
    .one `PowerLib.Flow.Basic,
    .one `PowerLib.Flow.Certificate,
    .one `PowerLib.Flow.Defs,
    .one `PowerLib.LibrarySearch,
    .one `PowerLib.Linear.Certificate,
    .one `PowerLib.Linear.Family,
    .one `PowerLib.Linear.Plant,
    .one `PowerLib.Linear.Positive,
    .one `PowerLib.Linear.Rate,
    .one `PowerLib.Linear.Rational,
    .one `PowerLib.Linear.Realization,
    .one `PowerLib.Linear.Stability,
    .one `PowerLib.Linear.Synthesis,
    .one `PowerLib.Linear.Transfer,
    .one `PowerLib.Linear.VerifiedSynthesis,
    .one `PowerLib.Map.Basic,
    .one `PowerLib.Map.Defs,
    .one `PowerLib.Port.Basic,
    .one `PowerLib.Port.Defs,
    .one `PowerLib.Port.Linear,
    .one `PowerLib.Spectral.Family,
    .one `PowerLib.Spectral.Global,
    .one `PowerLib.Spectral.LinearNamed,
    .one `PowerLib.Spectral.Local,
    .one `PowerLib.TMIO.Claim,
    .one `PowerLib.TMIO.ClaimElab,
    .one `PowerLib.TMIO.ClaimSyntax,
    .one `PowerLib.TMIO.Compare,
    .one `PowerLib.TMIO.ConnectionBase,
    .one `PowerLib.TMIO.Derived,
    .one `PowerLib.TMIO.Generate,
    .one `PowerLib.TMIO.KnowledgeKind,
    .one `PowerLib.TMIO.Relation,
    .one `PowerLib.TMIO.Representation]

@[default_target]
lean_lib LeanForControlSmoke where

/-- `lake build admission` cannot succeed until every module selected by the package's actual
library globs has passed admission, even if it omits the Architecture import. The default
targets are the libraries: plain `lake build` compiles them without this audit. -/
target admission pkg : Unit := do
  let ws ← getWorkspace
  let mut modules : Array Lake.Module := #[]
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      unless modules.any (·.name == mod.name) do modules := modules.push mod
  let jobs ← modules.mapM (·.leanArts.fetch)
  (Job.collectArray jobs).mapM fun _ => do
    let source := pkg.buildDir / "admission.lean"
    let receipt := pkg.buildDir / "admission.ok"
    let mut text := "import PowerLib.Architecture\n"
    for mod in modules do text := text ++ s!"import {mod.name}\n"
    let sources := modules.map fun m => s!"(`{m.name}, {repr m.leanFile.toString})"
    text := text ++ "set_option maxHeartbeats 0\nopen Lean Elab Command in\n" ++
      "run_cmd PowerLib.Architecture.auditModules #[" ++
      String.intercalate ", " sources.toList ++ "]\n"
    -- The collected jobs trace every built module, including the checker.
    -- Also trace the inventory itself, so adding or removing a module reruns
    -- admission. Failed checks never produce a successful receipt.
    IO.FS.createDirAll pkg.buildDir
    IO.FS.writeFile source text
    Lake.addTrace (BuildTrace.ofHash (Hash.ofString text) "admission source")
    buildFileUnlessUpToDate' receipt do
      let result ← IO.Process.output {
        cmd := ws.lakeEnv.lean.lean.toString
        args := #[source.toString]
        env := ws.augmentedEnvVars
      }
      unless result.exitCode == 0 do
        error s!"Whole-package admission failed:\n{result.stdout}\n{result.stderr}"
      IO.FS.writeFile receipt result.stdout
      logInfo result.stdout.trimAscii.toString
