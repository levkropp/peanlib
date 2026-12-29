import ModEqSignedTail
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.modEq_neg
  let proof := `Peanlib.CloudModEqSignedTail.negModulusIff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check0
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.negModulusIff


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.ModEq.of_neg'
  let proof := `Peanlib.CloudModEqSignedTail.negModulusForward
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check1
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.negModulusForward


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.ModEq.neg'
  let proof := `Peanlib.CloudModEqSignedTail.negModulusBackward
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check2
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.negModulusBackward


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.modEq_sub_iff_add_modEq'
  let proof := `Peanlib.CloudModEqSignedTail.translateRightLeft
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check3
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.translateRightLeft


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.modEq_sub_iff_add_modEq
  let proof := `Peanlib.CloudModEqSignedTail.translateRight
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check4
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.translateRight


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.sub_modEq_iff_modEq_add'
  let proof := `Peanlib.CloudModEqSignedTail.translateLeftLeft
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check5
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.translateLeftLeft


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.sub_modEq_iff_modEq_add
  let proof := `Peanlib.CloudModEqSignedTail.translateLeft
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check6
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.translateLeft


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.sub_modEq_zero
  let proof := `Peanlib.CloudModEqSignedTail.subZeroIff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check7
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.subZeroIff


run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AddCommGroup.modEq_zero
  let proof := `Peanlib.CloudModEqSignedTail.zeroModulusIff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let checked := `Peanlib.ModEqSignedTailFresh.check8
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudModEqSignedTail.zeroModulusIff

