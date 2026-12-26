import Mathlib.NumberTheory.FrobeniusNumber
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @frobeniusNumber_pair
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `frobeniusNumber_pair | throwError "raw actual original unavailable"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
   for ax in ←collectAxioms c do
     unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 IO.println (toJson rawDeps).compress