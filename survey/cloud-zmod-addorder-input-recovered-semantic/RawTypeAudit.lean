import Mathlib.Data.ZMod.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env←getEnv
  let some (.thmInfo raw):=env.find? `ZMod.addOrderOf_coe' | throwError "actual indexed source not a theorem"
  let mut deps:Array String:=#[]
  for c in raw.type.getUsedConstants do
    for ax in ←collectAxioms c do
      unless deps.contains ax.toString do deps:=deps.push ax.toString
  IO.println (toJson deps).compress
#check @ZMod.addOrderOf_coe'
