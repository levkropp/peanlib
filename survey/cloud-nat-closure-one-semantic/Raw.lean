import Mathlib.Algebra.Group.Submonoid.Membership
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.addSubmonoidClosure_one
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Nat.addSubmonoidClosure_one | throwError "actual original unavailable"
 let mut deps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless deps.contains ax.toString do deps:=deps.push ax.toString
 IO.println (toJson deps).compress
