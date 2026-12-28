import BinaryGenericCastRepair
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
  let source := `ZNum.cast_to_int
  let proof := `Peanlib.BinaryGenericCastRepair.zCastInt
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.zCastInt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PosNum.cast_sub'
  let proof := `Peanlib.BinaryGenericCastRepair.pSubCast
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.pSubCast

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Num.cast_sub'
  let proof := `Peanlib.BinaryGenericCastRepair.nSubCast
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.nSubCast

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZNum.cast_add
  let proof := `Peanlib.BinaryGenericCastRepair.zCastAdd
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.zCastAdd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZNum.cast_mul
  let proof := `Peanlib.BinaryGenericCastRepair.zCastMul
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.zCastMul

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZNum.of_intCast
  let proof := `Peanlib.BinaryGenericCastRepair.zFromIntCast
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.zFromIntCast

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZNum.of_natCast
  let proof := `Peanlib.BinaryGenericCastRepair.zFromNatCast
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.BinaryGenericCastRepair.zFromNatCast
