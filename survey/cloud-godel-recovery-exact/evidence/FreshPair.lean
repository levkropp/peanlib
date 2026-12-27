import ExactHost
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
 let source := (Name.str (Name.str (Name.num `_private.Mathlib.Logic.Godel.GodelBetaFunction 0) "Nat") "pairwise_coprime_coprimes")
 unless source.toString == "_private.Mathlib.Logic.Godel.GodelBetaFunction.0.Nat.pairwise_coprime_coprimes" do throwError "source name spelling mismatch"
 let env←getEnv
 let proof := `Peanlib.CloudGodelExact.exactPairwise
 let some (.thmInfo raw):=env.find? source | throwError "native source theorem missing"
 let some (.thmInfo clean):=env.find? proof | throwError "saved proof absent"
 let mut pending:=clean.type.getUsedConstants.toList++clean.value.getUsedConstants.toList
 let mut seen:NameSet:={}
 while !pending.isEmpty do
  let c:=pending.head!
  pending:=pending.tail!
  if c==source then throwError "source theorem used as proof transitively"
  unless seen.contains c do
   seen:=seen.insert c
   if let some decl:=env.find? c then
    let more:=decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
    pending:=more++pending
 for root in [`Replay.exportedNegative,`Replay.verified] do
  unless seen.contains root do throwError "actual PA proof root missing"
 unless (←collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let .ok true:=Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact comparison rejected"
 let .ok _:=Kernel.check env {} (Expr.letE `_checked raw.type (mkConst proof) (.bvar 0) false) | throwError "fresh actual source typed assignment rejected"
 IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudGodelExact.exactPairwise
