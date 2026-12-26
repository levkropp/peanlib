import Mathlib.NumberTheory.ADEInequality
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @ADEInequality.classification
run_cmd liftTermElabM do
  let c ← getConstInfo `ADEInequality.classification
  let mut deps : Array String := #[]
  for n in c.type.getUsedConstants do
    for ax in ← collectAxioms n do
      unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println (toJson deps).compress
