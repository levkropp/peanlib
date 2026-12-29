import Mathlib.Order.Monotone.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  for n in [`Nat.pow_monotoneOn,`Nat.pow_self_strictMonoOn] do
    let some (.thmInfo t) := (← getEnv).find? n | throwError "missing source"
    let mut deps : Array String := #[]
    for c in t.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax.toString do deps := deps.push ax.toString
    IO.println (n.toString++" "++(toJson deps).compress)
