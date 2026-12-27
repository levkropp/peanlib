import Mathlib.Algebra.Order.Ring.GeomSum
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.geomSum_lt
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.geomSum_lt | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.toList.contains "propext" do throwError "expected native quotient/Finset source dependencies"
  IO.println (toJson rawDeps).compress
