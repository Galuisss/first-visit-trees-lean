import Lean
import Interaction

open Lean

/- List safe declarations by their defining module, including private lemmas.
   leanexport will add their transitive dependencies. -/
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let roots : List Name := [`Interaction]
  for (name, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? name then
      if roots.any (·.isPrefixOf modules[i.toNat]!) && !info.isUnsafe && !info.isPartial then
        IO.println name.toString
