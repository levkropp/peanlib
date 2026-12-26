import Mathlib.Data.Nat.Digits.Lemmas
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @List.sum_fixedLengthDigits_sum
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `List.sum_fixedLengthDigits_sum | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress


