import Mathlib.NumberTheory.SumPrimeReciprocals
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @one_half_le_sum_primes_ge_one_div
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `one_half_le_sum_primes_ge_one_div | throwError "actual original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
