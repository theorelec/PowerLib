import Lake
open Lake DSL System Lean

package powerlib where
  packagesDir := ".."
  version := v!"0.1.0"
  description := "Theorems for power systems and power electronics in Lean 4 and Agda"
  keywords := #["power-systems", "power-electronics", "control", "stability", "theorem-proving"]
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
require LeanForControl from git "https://github.com/AnandGokhale/LeanForControl.git" @ "7507ed04d94068fe3e7d4624b3383433a861bea7"

lean_lib PowerLib where
  roots := #[`PowerLib]
  globs := #[.andSubmodules `PowerLib]

lean_lib PowerLibTest where
  roots := #[`PowerLibTest]
  globs := #[.submodules `PowerLibTest]

lean_lib PowerLibExample where
  roots := #[`PowerLibExample.Use]
  globs := #[.submodules `PowerLibExample]

/-- The public build cannot succeed until every module selected by the package's actual
library globs has passed admission, even if it omits the Architecture import. -/
@[default_target]
target powerlib pkg : Unit := do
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
    -- The module inventory is one array literal; with ~1600 entries it exceeds the
    -- default recursion depth of the code generator, so raise that limit here.
    text := text ++ "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n" ++
      "open Lean Elab Command in\nrun_cmd PowerLib.Architecture.auditModules #[" ++
      String.intercalate ", " sources.toList ++ "]\n"
    -- Audit the actual Lake module inventory, including newly added modules not
    -- yet imported by the public umbrella. Categories come from source attributes.
    text := text ++ "run_cmd PowerLib.Registry.auditCompatibilityInEnvironment\n"
    text := text ++ "run_cmd PowerLib.Knowledge.auditEnvironment\n"
    -- Scaffold ownership lives in Agda source, not in a compiled Lean dependency.
    -- Re-read it at admission and include its contents in the success receipt's trace.
    text := text ++ "run_cmd Lean.Elab.Command.liftTermElabM LibraryStructure.auditScaffolds\n"
    -- The collected jobs trace every built module, including the checker.
    -- Also trace the inventory itself, so adding or removing a module reruns
    -- admission. Failed checks never produce a successful receipt.
    IO.FS.createDirAll pkg.buildDir
    IO.FS.writeFile source text
    Lake.addTrace (BuildTrace.ofHash (Hash.ofString text) "admission source")
    let scaffolds := (← (pkg.dir / "PowerLib").walkDir).filter (·.extension == some "agda")
    for path in scaffolds.qsort (fun a b => a.toString < b.toString) do
      let content ← IO.FS.readFile path
      Lake.addTrace (BuildTrace.ofHash (Hash.ofString (path.toString ++ "\n" ++ content))
        "scaffold source")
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
