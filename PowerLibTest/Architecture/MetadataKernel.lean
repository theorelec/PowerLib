import PowerLib

-- Public kernel and transitive-axiom audit.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut roots := PowerLib.Registry.theoremNames env
  -- Public definitions support model semantics even without theorem attributes.
  for (root, info) in env.constants do
    if root.getRoot == `PowerLib && !info.isUnsafe then
      roots := roots.push root
  -- Registered declarations outside the namespace remain admission roots.
  if let some (root, axiomName) := PowerLib.Search.axiomViolation? env roots then
    throwError "Unexpected axiom {axiomName} in {root}"
  logInfo "POWERLIB_KERNEL_OK"
