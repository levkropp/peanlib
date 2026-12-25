import Mathlib.NumberTheory.Real.Irrational
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @irrational_sqrt_two
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `irrational_sqrt_two | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress




