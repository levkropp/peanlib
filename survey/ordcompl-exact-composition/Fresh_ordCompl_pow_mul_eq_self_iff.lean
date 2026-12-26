import ExactOrdCompl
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
  let src := `Nat.ordCompl_pow_mul_eq_self_iff
  let dst := `Peanlib.OrdComplExact.ordCompl_pow_mul_eq_self_iff
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `NotDvdPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA source receipt absent"
  unless dependency env `NoDvdMulPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA source receipt absent"
  unless dependency env `PowStripPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA source receipt absent"
  if dependency env `Nat.ordCompl_eq_self_iff_zero_or_not_dvd {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.ordCompl_pow_mul_eq_self_iff {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.ordCompl_dvd_ordCompl_iff_dvd {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.OrdComplExact.ordCompl_pow_mul_eq_self_iff
