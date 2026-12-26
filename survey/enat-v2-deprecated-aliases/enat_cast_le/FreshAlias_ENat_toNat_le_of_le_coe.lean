import Exact_toNat_le_of_le_natCast
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def dependency (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then dependency env target seen ns
    else
      match env.find? n |>.bind (fun i => i.value? true) with
      | some v => dependency env target (seen.insert n) (v.getUsedConstants.toList ++ ns)
      | none => dependency env target (seen.insert n) ns
set_option maxHeartbeats 64000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `ENat.toNat_le_of_le_coe
  let dst := `Peanlib.ENatExact.toNat_le_of_le_natCast
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `Replay.verified {} clean.value.getUsedConstants.toList do throwError "actual PA proof dependency absent"
  unless dependency env `Replay.arithmetic {} clean.value.getUsedConstants.toList do throwError "actual PA arithmetic interpretation absent"
  unless dependency env `ENat.toNat_le_of_le_natCast {} raw.value.getUsedConstants.toList do throwError "alias original owner mismatch"
  if dependency env `ENat.toNat_le_of_le_natCast {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  unless rawDeps.isEmpty do throwError "unexpected raw type dependencies"
  let checked := `Peanlib.AliasRaw.checked
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst dst})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ENatExact.toNat_le_of_le_natCast
