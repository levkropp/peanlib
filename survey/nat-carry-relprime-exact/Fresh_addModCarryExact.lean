import ExactCarryRelPrime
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
  let src := `Nat.add_mod_add_ite
  let dst := `RootExtract.CarryRelPrime.addModCarryExact
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `CarryLowReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA proof dependency absent"
  unless dependency env `CarryHighReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA carry high branch missing"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  unless rawDeps.isEmpty do throwError "unexpected raw type axioms"
  let checked := `RootExtract.CarryRelPrime.rawChecked
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst dst})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms RootExtract.CarryRelPrime.addModCarryExact
