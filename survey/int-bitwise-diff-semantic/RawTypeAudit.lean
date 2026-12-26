import Mathlib.Data.Int.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Int.bitwise_diff
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Int.bitwise_diff | throwError "actual original missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  unless rawDeps==#["propext"] do throwError "raw original type dependencies changed"
  let args:=raw.type.getAppArgs
  let .ok false := Kernel.isDefEq env {} args[1]! args[2]! | throwError "function equality unexpectedly defeq"
  IO.println (toJson rawDeps).compress
  IO.println "original functions are not kernel definitionally equal; no exact credit"
