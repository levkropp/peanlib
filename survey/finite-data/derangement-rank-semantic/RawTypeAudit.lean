import Mathlib.Combinatorics.Derangements.Finite
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @card_derangements_eq_numDerangements
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `card_derangements_eq_numDerangements | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
