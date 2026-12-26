import RawProducts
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
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Int.mul_mem_zero_one_two_three_four_iff
  let dst := `Peanlib.ScopeListSum.rawProduct01234
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `Replay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA proof dependency absent"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  unless rawDeps.isEmpty do throwError "raw source type axiom dependencies"
  let .ok _ := Kernel.check env {} (mkConst dst) | throwError "fresh raw theorem kernel check rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ScopeListSum.rawProduct01234

theorem freshRawProduct01234 : type_of% @Int.mul_mem_zero_one_two_three_four_iff := Peanlib.ScopeListSum.rawProduct01234
#print axioms freshRawProduct01234
