import NilpotentPort
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def exactDependencyClosure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then exactDependencyClosure env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      exactDependencyClosure env (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Commute.add_pow_dvd_pow_of_pow_eq_zero_right
  let proof := `Peanlib.CloudNilpotent.addDvdRight
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`Commute.pow_dvd_add_pow_of_pow_eq_zero_right,`Commute.pow_dvd_add_pow_of_pow_eq_zero_left,`Commute.pow_dvd_pow_of_sub_pow_eq_zero,`Commute.pow_dvd_pow_of_add_pow_eq_zero,`Commute.pow_dvd_sub_pow_of_pow_eq_zero_right,`Commute.pow_dvd_sub_pow_of_pow_eq_zero_left,`Commute.add_pow_dvd_pow_of_pow_eq_zero_right,`Commute.add_pow_dvd_pow_of_pow_eq_zero_left,`dvd_nsmul_of_dvd,`dvd_zsmul_of_dvd] do
    if closure.contains forbidden then throwError "opaque-inclusive original source proof used"
  for n in [`Replay.verified,`Replay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  unless rawDeps.isEmpty do throwError "raw source unexpectedly has axioms"
  addDecl (.thmDecl {name := `Peanlib.CloudNilpotent.addDvdRightFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudNilpotent.addDvdRightFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudNilpotent.addDvdRight
#print axioms Peanlib.CloudNilpotent.addDvdRightFreshRaw
