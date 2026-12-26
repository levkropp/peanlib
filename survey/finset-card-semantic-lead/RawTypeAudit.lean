import Mathlib.Data.Finset.Card
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Finset.card_le_card
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Finset.card_le_card | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  unless rawDeps.size==3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected original type dependencies"
  IO.println (toJson rawDeps).compress
