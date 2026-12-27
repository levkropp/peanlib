import Mathlib.Algebra.Order.Antidiag.Nat
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.ne_zero_of_mem_finMulAntidiag
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.ne_zero_of_mem_finMulAntidiag | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
