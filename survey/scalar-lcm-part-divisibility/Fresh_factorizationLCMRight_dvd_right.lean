import ExactLCMDvd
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
  let src := `Nat.factorizationLCMRight_dvd_right
  let dst := `Peanlib.LCMProjection.factorizationLCMRight_dvd_right
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `Replay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA factor-list receipt absent"
  unless dependency env `CoprimePowPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA distinct-prime powers receipt absent"
  unless dependency env `CoprimeProductReplay.arithmetic {} clean.value.getUsedConstants.toList do throwError "actual new PA arithmetic interpretation absent"
  unless dependency env `CoprimeProductReplay.verified {} clean.value.getUsedConstants.toList do throwError "actual new PA verified receipt absent"
  unless dependency env `PowBoundPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA division source receipt absent"
  unless dependency env `PartDvdReplay.arithmetic {} clean.value.getUsedConstants.toList do throwError "actual PA division source receipt absent"
  unless dependency env `PartDvdReplay.verified {} clean.value.getUsedConstants.toList do throwError "actual PA division source receipt absent"
  unless dependency env `ValMulPAReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA division source receipt absent"
  if dependency env `Nat.factorizationLCMLeft_dvd_left {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMRight_dvd_right {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.dvd_iff_prime_pow_dvd_dvd {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.ordProj_dvd_ordProj_iff_dvd {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMLeft_zero_left {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMLeft_zero_right {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCRight_zero_left {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMRight_zero_right {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMLeft_pos {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMRight_pos {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env `Nat.factorizationLCMLeft_mul_factorizationLCMRight {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.LCMProjection.factorizationLCMRight_dvd_right
