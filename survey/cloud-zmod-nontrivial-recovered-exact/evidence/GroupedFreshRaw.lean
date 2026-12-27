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
  let source := `ZMod.nontrivial
  let proof := `Peanlib.CloudZModNontrivial.nontrivial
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
  let checked := `Peanlib.CloudZModNontrivialFresh.nontrivial
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudZModNontrivial.nontrivial

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.nontrivial'
  let proof := `Peanlib.CloudZModNontrivial.nontrivialZero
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
  let checked := `Peanlib.CloudZModNontrivialFresh.nontrivialZero
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudZModNontrivial.nontrivialZero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `NeZero.one_le
  let proof := `Peanlib.CloudZModNontrivial.nonzeroOneLe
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
  let checked := `Peanlib.CloudZModNontrivialFresh.nonzeroOneLe
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudZModNontrivial.nonzeroOneLe
