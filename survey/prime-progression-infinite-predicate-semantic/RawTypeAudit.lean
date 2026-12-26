import Mathlib.NumberTheory.PrimesCongruentOne
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option linter.deprecated false
#check @Nat.infinite_setOfPred_prime_modEq_one
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.infinite_setOfPred_prime_modEq_one | throwError "actual original source theorem absent"
  let mut deps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println (toJson deps).compress
