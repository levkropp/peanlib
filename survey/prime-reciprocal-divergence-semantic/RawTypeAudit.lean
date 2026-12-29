import Mathlib.NumberTheory.SumPrimeReciprocals
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @not_summable_one_div_on_primes
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `not_summable_one_div_on_primes | throwError "actual original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress

