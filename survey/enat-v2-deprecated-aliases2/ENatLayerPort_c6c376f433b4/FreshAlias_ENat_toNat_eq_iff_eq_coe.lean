import ENatLayerPort_c6c376f433b4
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
  let src := `ENat.toNat_eq_iff_eq_coe
  let dst := `Peanlib.ENatLayer.enatl_auto_enat_tonat_eq_iff_eq_natcast
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `Replay_enatl_liftcode_c6c376f433b4.verified {} clean.value.getUsedConstants.toList do throwError "actual PA proof dependency absent"
  unless dependency env `ENat.toNat_eq_iff_eq_natCast {} raw.value.getUsedConstants.toList do throwError "alias original owner mismatch"
  if dependency env `ENat.toNat_eq_iff_eq_natCast {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ENatLayer.enatl_auto_enat_tonat_eq_iff_eq_natcast
