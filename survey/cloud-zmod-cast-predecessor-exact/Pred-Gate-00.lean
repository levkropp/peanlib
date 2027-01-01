import ZModCastPredPort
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
  let source := `ZMod.cast_neg_one
  unless source.toString == "ZMod.cast_neg_one" do throwError "exact source identity mismatch"
  let proof := `Peanlib.CloudZModCastPred.castNegOneCF
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`ZMod.cast_one,`ZMod.cast_add,`ZMod.cast_mul,`ZMod.cast_neg,`ZMod.cast_sub,`ZMod.cast_natCast,`ZMod.cast_intCast,`ZMod.cast_one',`ZMod.cast_add',`ZMod.cast_mul',`ZMod.cast_sub',`ZMod.cast_natCast',`ZMod.cast_intCast',`ZMod.cast_pow,`ZMod.cast_pow',`ZMod.castHom_injective,`ZMod.cast_neg_one,`ZMod.cast_sub_one] do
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "unexpected raw dependencies"
  IO.println (toJson rawDeps).compress
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
#print axioms Peanlib.CloudZModCastPred.castNegOneCF
