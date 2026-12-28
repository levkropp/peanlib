import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd liftTermElabM do
  let env ← getEnv
  for source in #[`Rat.forall,`Rat.exists] do
    let some (.thmInfo raw) := env.find? source | throwError "missing original"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    IO.println (toJson (source.toString, rawDeps)).compress
