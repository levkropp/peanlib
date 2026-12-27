import GroupedPort
import Lean.Util.CollectAxioms
open Lean Elab Command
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
  let source := `SignType.trichotomy
  let proof := `Peanlib.CloudSignOrder.trichotomy
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.trichotomy
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.trichotomy

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.nonneg_iff
  let proof := `Peanlib.CloudSignOrder.nonneg_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.nonneg_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.nonneg_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.nonneg_iff_ne_neg_one
  let proof := `Peanlib.CloudSignOrder.nonneg_iff_ne_neg_one
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.nonneg_iff_ne_neg_one
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.nonneg_iff_ne_neg_one

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.nonpos_iff
  let proof := `Peanlib.CloudSignOrder.nonpos_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.nonpos_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.nonpos_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.nonpos_iff_ne_one
  let proof := `Peanlib.CloudSignOrder.nonpos_iff_ne_one
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.nonpos_iff_ne_one
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.nonpos_iff_ne_one

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.le_neg_one_iff
  let proof := `Peanlib.CloudSignOrder.le_neg_one_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.le_neg_one_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.le_neg_one_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.one_le_iff
  let proof := `Peanlib.CloudSignOrder.one_le_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.one_le_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.one_le_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_one_le
  let proof := `Peanlib.CloudSignOrder.neg_one_le
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.neg_one_le
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_one_le

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.le_one
  let proof := `Peanlib.CloudSignOrder.le_one
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.le_one
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.le_one

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.self_eq_neg_iff
  let proof := `Peanlib.CloudSignOrder.self_eq_neg_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.self_eq_neg_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.self_eq_neg_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_eq_self_iff
  let proof := `Peanlib.CloudSignOrder.neg_eq_self_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.neg_eq_self_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_eq_self_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_eq_zero_iff
  let proof := `Peanlib.CloudSignOrder.neg_eq_zero_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.neg_eq_zero_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_eq_zero_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_le_neg_iff
  let proof := `Peanlib.CloudSignOrder.neg_le_neg_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA arithmetic root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let checked := `Peanlib.CloudSignOrderFresh.neg_le_neg_iff
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_le_neg_iff
