import LinearEndPort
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
  let source := `Module.End.surjective_of_iterate_surjective
  let proof := `Peanlib.CloudLinearEnd.surjectiveReverse
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`Module.End.pow_apply,`Module.End.iterate_injective,`Module.End.iterate_surjective,`Module.End.iterate_bijective,`Module.End.pow_map_zero_of_le,`Module.End.injective_of_iterate_injective,`Module.End.surjective_of_iterate_surjective,`Module.End.id_pow,`Module.End.coe_pow,`Module.End.iterate_succ',`Module.End.commute_pow_left_of_commute] do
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
  IO.println (toJson rawDeps).compress
  if rawDeps.isEmpty then
    addDecl (.thmDecl {name := `Peanlib.CloudLinearEnd.surjectiveReverseFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
    unless (← collectAxioms `Peanlib.CloudLinearEnd.surjectiveReverseFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  else
    let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
#print axioms Peanlib.CloudLinearEnd.surjectiveReverse
