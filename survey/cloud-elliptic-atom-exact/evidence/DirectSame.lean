import AtomHost
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
 let env←getEnv
 let source := `IsEllipticNet.atom_same
 let proof := `Peanlib.EDSAtomIndex.exactSame
 let some (.thmInfo raw):=env.find? source | throwError "actual source theorem missing"
 let some (.thmInfo clean):=env.find? proof | throwError "saved proof absent"
 unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
 let lev := raw.levelParams.map Level.param
 let proofExpr := mkConst proof lev
 let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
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
 for root in [`AtomIndexReplay.arithmetic,`AtomIndexReplay.verified,`HalfReplay.exportedNegative,`HalfReplay.verified,`Replay.arithmetic,`Replay.verified,`MulReplay.arithmetic,`MulReplay.verified] do
  unless seen.contains root do throwError "actual PA proof root missing: {root}"
 unless (←collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let .ok true:=Kernel.isDefEq env {} raw.type cleanType | throwError "kernel exact comparison rejected"
 unless rawDeps.isEmpty do throwError "raw source type dependencies not empty"
 addDecl (.thmDecl {name:=`Peanlib.EDSAtomIndex.checkedRawSame,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
 unless (←collectAxioms `Peanlib.EDSAtomIndex.checkedRawSame).isEmpty do throwError "fresh raw exact assignment has axioms"
#print axioms Peanlib.EDSAtomIndex.exactSame
