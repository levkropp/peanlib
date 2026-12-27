import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
 let env←getEnv
 let source := `Rat.den_le_and_le_num_le_of_sub_lt_one_div_den_sq
 let some (.thmInfo raw):=env.find? source | throwError "actual indexed source theorem not found"
 let mut deps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless deps.contains ax.toString do deps:=deps.push ax.toString
 IO.println (toJson deps).compress
