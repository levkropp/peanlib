import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Rat.finite_rat_abs_sub_lt_one_div_den_sq
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Rat.finite_rat_abs_sub_lt_one_div_den_sq | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress


