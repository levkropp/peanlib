import ExactDecimalOffset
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
  let src := `Nat.toDigitsCore_lens_eq_aux
  let dst := `Peanlib.DecimalOffsetExact.raw_aux
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `Replay.arithmetic {} clean.value.getUsedConstants.toList do throwError "actual PA arithmetic interpretation absent"
  unless dependency env `Replay.verified {} clean.value.getUsedConstants.toList do throwError "actual PA checked proof absent"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.DecimalOffsetExact.FreshRaw,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst dst})
  unless (← collectAxioms `Peanlib.DecimalOffsetExact.FreshRaw).isEmpty do throwError "fresh raw declaration axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.DecimalOffsetExact.raw_aux
