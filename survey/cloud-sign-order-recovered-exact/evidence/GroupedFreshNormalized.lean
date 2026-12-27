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
  let source := `SignType.neg_one_lt_iff
  let proof := `Peanlib.CloudSignOrder.neg_one_lt_iff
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_one_lt_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.lt_one_iff
  let proof := `Peanlib.CloudSignOrder.lt_one_iff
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.lt_one_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_iff
  let proof := `Peanlib.CloudSignOrder.neg_iff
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.pos_iff
  let proof := `Peanlib.CloudSignOrder.pos_iff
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.pos_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.not_lt_neg_one
  let proof := `Peanlib.CloudSignOrder.not_lt_neg_one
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.not_lt_neg_one

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.not_one_lt
  let proof := `Peanlib.CloudSignOrder.not_one_lt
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.not_one_lt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_one_lt_one
  let proof := `Peanlib.CloudSignOrder.neg_one_lt_one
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_one_lt_one

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.neg_lt_neg_iff
  let proof := `Peanlib.CloudSignOrder.neg_lt_neg_iff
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected full original type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudSignOrder.neg_lt_neg_iff
