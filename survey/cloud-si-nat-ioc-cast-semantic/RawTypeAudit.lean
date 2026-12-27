import Mathlib.Data.Int.CardIntervalMod
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.Ioc_filter_modEq_cast
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Nat.Ioc_filter_modEq_cast | throwError "actual original unavailable"
 let mut deps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless deps.contains ax.toString do deps:=deps.push ax.toString
 IO.println (toJson deps).compress
