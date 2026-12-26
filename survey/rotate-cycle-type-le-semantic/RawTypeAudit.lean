import Mathlib.GroupTheory.Perm.Fin
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @cycleType_finRotate_of_le
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `cycleType_finRotate_of_le | throwError "actual original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
