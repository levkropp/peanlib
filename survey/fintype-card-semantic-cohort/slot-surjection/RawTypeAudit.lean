import Mathlib.Data.Fintype.Card
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Fintype.card_le_of_surjective
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Fintype.card_le_of_surjective | throwError "actual raw source missing"
  unless raw.levelParams.length == 2 do throwError "unexpected source universe count"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Quot.sound" && rawDeps.contains "Classical.choice" do throwError "source type dependency set changed"
  IO.println (toJson rawDeps).compress
