import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.Partition.partition_zero_parts
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.Partition.partition_zero_parts | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
