import Mathlib.Logic.Godel.GodelBetaFunction
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
 let source := (Name.str (Name.str (Name.num `_private.Mathlib.Logic.Godel.GodelBetaFunction 0) "Nat") "pairwise_coprime_coprimes")
 unless source.toString == "_private.Mathlib.Logic.Godel.GodelBetaFunction.0.Nat.pairwise_coprime_coprimes" do throwError "source name spelling mismatch"
 let env←getEnv
 let some (.thmInfo raw):=env.find? source | throwError "actual indexed source not theorem"
 let mut deps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless deps.contains ax.toString do deps:=deps.push ax.toString
 IO.println (toJson deps).compress
