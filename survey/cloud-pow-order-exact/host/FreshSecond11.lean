import PowOrderPort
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
  let source := `le_self_nsmul
  let proof := `Peanlib.CloudPowOrder.addSelfLe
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
  let checked := `Peanlib.FinVectorFresh.le_self_nsmul
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.addSelfLe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_right_strictMono'
  let proof := `Peanlib.CloudPowOrder.exponentStrict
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
  let checked := `Peanlib.FinVectorFresh.pow_right_strictMono'
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.exponentStrict

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_lt_pow_right'
  let proof := `Peanlib.CloudPowOrder.exponentLt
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
  let checked := `Peanlib.FinVectorFresh.pow_lt_pow_right'
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.exponentLt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_left_strictMono
  let proof := `Peanlib.CloudPowOrder.strictBaseMono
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
  let checked := `Peanlib.FinVectorFresh.pow_left_strictMono
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.strictBaseMono

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_lt_pow_left'
  let proof := `Peanlib.CloudPowOrder.strictBaseLt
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
  let checked := `Peanlib.FinVectorFresh.pow_lt_pow_left'
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.strictBaseLt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_le_pow_left'
  let proof := `Peanlib.CloudPowOrder.baseLe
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
  let checked := `Peanlib.FinVectorFresh.pow_le_pow_left'
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.baseLe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_left_mono
  let proof := `Peanlib.CloudPowOrder.baseMono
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
  let checked := `Peanlib.FinVectorFresh.pow_left_mono
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.baseMono

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `nsmul_le_nsmul
  let proof := `Peanlib.CloudPowOrder.addCombinedLe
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
  let checked := `Peanlib.FinVectorFresh.nsmul_le_nsmul
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.addCombinedLe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_le_pow
  let proof := `Peanlib.CloudPowOrder.combinedLe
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
  let checked := `Peanlib.FinVectorFresh.pow_le_pow
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.combinedLe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `le_pow_sup
  let proof := `Peanlib.CloudPowOrder.supPow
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
  let checked := `Peanlib.FinVectorFresh.le_pow_sup
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.supPow

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pow_inf_le
  let proof := `Peanlib.CloudPowOrder.infPow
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
  let checked := `Peanlib.FinVectorFresh.pow_inf_le
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudPowOrder.infPow
