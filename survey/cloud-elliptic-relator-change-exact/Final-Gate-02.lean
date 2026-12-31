import RelatorChangePort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
 let env←getEnv
 let source := `IsEllipticNet.rel_neg
 let proof := `Peanlib.EDSAtomIndex.exactRelAllNeg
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
  if [`IsEllipticNet.rel_eq,`IsEllipticNet.atomRel_two_mul,`IsEllipticNet.atomRel_eq,`IsEllipticNet.rel_neg,`IsEllipticNet.atom_same,`IsEllipticNet.neg_atom,`IsEllipticNet.atom_mul_atom,`IsEllipticNet.atomRel_same₁₂,`IsEllipticNet.atomRel_same₁₃,`IsEllipticNet.atomRel_same₁₄,`IsEllipticNet.atomRel_same₂₃,`IsEllipticNet.atomRel_same₂₄,`IsEllipticNet.atomRel_same₃₄].contains c then throwError "source theorem used as proof transitively: {c}"
  unless seen.contains c do
   seen:=seen.insert c
   if let some decl:=env.find? c then
    let more:=decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
    pending:=more++pending
 for root in [`AtomIndexReplay.arithmetic,`AtomIndexReplay.verified,`HalfReplay.exportedNegative,`HalfReplay.verified,`Replay.arithmetic,`Replay.verified] do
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
#print axioms Peanlib.EDSAtomIndex.exactRelAllNeg
