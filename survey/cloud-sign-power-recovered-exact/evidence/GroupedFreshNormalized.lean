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
  let source := `SignType.pow_odd
  let proof := `Peanlib.CloudSignPower.powOdd
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA negative export root absent"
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
#print axioms Peanlib.CloudSignPower.powOdd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.pow_even
  let proof := `Peanlib.CloudSignPower.powEven
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA negative export root absent"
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
#print axioms Peanlib.CloudSignPower.powEven

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.zpow_odd
  let proof := `Peanlib.CloudSignPower.zpowOdd
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA negative export root absent"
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
#print axioms Peanlib.CloudSignPower.zpowOdd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SignType.zpow_even
  let proof := `Peanlib.CloudSignPower.zpowEven
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA negative export root absent"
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
#print axioms Peanlib.CloudSignPower.zpowEven
