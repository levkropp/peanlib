import BinaryShiftAlias
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PosNum.shiftr_eq_shiftRight
  let proof := `Peanlib.BinaryShiftAlias.exactPR
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof transitively"
    unless seen.contains c do
      seen := seen.insert c
      if let some decl := env.find? c then
        let more := decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
        pending := more ++ pending
  for dependency in [`Replay.exportedNegative,`Replay.verified] do
    unless seen.contains dependency do throwError "actual PA component not used transitively: {dependency}"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact conversion"
  unless rawDeps.isEmpty do throwError "unexpected raw source type dependencies"
  addDecl (.thmDecl {name:=`Peanlib.BinaryShiftAlias.checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms `Peanlib.BinaryShiftAlias.checked).isEmpty do throwError "raw declaration was not zero axioms"#print axioms Peanlib.BinaryShiftAlias.exactPR



#print axioms Peanlib.BinaryShiftAlias.checked

