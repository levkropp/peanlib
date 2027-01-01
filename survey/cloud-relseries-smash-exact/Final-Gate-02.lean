import RelSeriesSmashPort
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
  let source := `RelSeries.smash_succ_castAdd
  let proof := `Peanlib.CloudRelSeriesSmash.smashSuccCastAdd
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`RelSeries.smash_castLE,`RelSeries.smash_castAdd,`RelSeries.smash_succ_castAdd,`RelSeries.smash_natAdd,`RelSeries.smash_succ_natAdd,`RelSeries.head_smash,`RelSeries.last_smash,`RelSeries.length_toList,`RelSeries.toList_ne_nil,`RelSeries.toList_getElem,`RelSeries.head_toList,`RelSeries.toList_getElem_zero_eq_head,`RelSeries.getLast_toList,`RelSeries.mem_toList,`RelSeries.isChain_toList,`RelSeries.toList_fromListIsChain,`RelSeries.head_fromListIsChain,`RelSeries.toList_eraseLast,`RelSeries.toList_tail,`RelSeries.toList_append,`RelSeries.toList_cons,`RelSeries.toList_snoc,`RelSeries.append_apply_left,`RelSeries.append_apply_right,`RelSeries.head_append,`RelSeries.last_append,`RelSeries.cons_cast_succ,`RelSeries.snoc_castSucc,`RelSeries.snoc_cast_castSucc,`RelSeries.head_snoc,`RelSeries.last_snoc,`RelSeries.last_cons,`RelSeries.mem_snoc,`RelSeries.last_snoc'] do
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
    addDecl (.thmDecl {name := `Peanlib.CloudRelSeriesSmash.smashSuccCastAddFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
    unless (← collectAxioms `Peanlib.CloudRelSeriesSmash.smashSuccCastAddFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  else
    let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
#print axioms Peanlib.CloudRelSeriesSmash.smashSuccCastAdd
