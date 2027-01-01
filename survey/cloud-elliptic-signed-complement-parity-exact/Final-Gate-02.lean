import ComplEvenPort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
 let env←getEnv
 let source := `complEDS_even
 let proof := `Peanlib.EDSRec.exactComplEvenSigned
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
  if [`normEDS_neg,`complEDS₂_neg,`complEDS_even,`complEDS_odd,`complEDS_neg,`complEDS₂_mul_b,`normEDS_even,`normEDS_odd,`preNormEDS_mul_complEDS₂,`normEDS_mul_complEDS₂,`normEDS_dvd_normEDS_two_mul,`preNormEDS_even,`preNormEDS_odd,`preNormEDS_neg,`map_complEDS₂,`map_normEDS,`map_preNormEDS,`map_preNormEDS',`preNormEDS'_even,`preNormEDS'_odd,`preNormEDS'.eq_6].contains c then throwError "original recurrence proof used: {c}"
  unless seen.contains c do
   seen:=seen.insert c
   if let some decl:=env.find? c then
    let more:=decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
    pending:=more++pending
 for root in [`Replay.exportedNegative,`Replay.verified,`OddHalfReplay.exportedNegative,`OddHalfReplay.verified] do
  unless seen.contains root do throwError "actual PA proof root missing: {root}"
 unless (←collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let .ok true:=Kernel.isDefEq env {} raw.type cleanType | throwError "kernel exact comparison rejected"
 unless !rawDeps.isEmpty do throwError "expected raw source type dependency; use direct mode otherwise"
 let .ok _:=Kernel.check env {} (Expr.letE `_checked raw.type proofExpr (.bvar 0) false) | throwError "fresh actual source typed assignment rejected"
 IO.println (toJson rawDeps).compress
#print axioms Peanlib.EDSRec.exactComplEvenSigned
