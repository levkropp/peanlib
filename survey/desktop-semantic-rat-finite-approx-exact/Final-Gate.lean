import RatApproxExact
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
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
  let source := `Rat.finite_rat_abs_sub_lt_one_div_den_sq
  let proof := `RatApproxExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "actual original theorem missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [source, `Rat.den_le_and_le_num_le_of_sub_lt_one_div_den_sq,
    `Peanlib.CloudFiniteRatApproxRecovery.codedToRaw,
    `Peanlib.CloudFiniteRatApproxRecovery.codedIffOrdinary,
    `Peanlib.CloudFiniteRatApproxRecovery.goodIffGap,
    `Peanlib.CloudFiniteRatApproxRecovery.codedTarget] do
    if closure.contains forbidden then throwError "opaque-inclusive original or old semantic proof used: {forbidden}"
  for n in [`RatApproxReplay.verified, `RatApproxReplay.arithmetic,
    `RatFLTAddReplay.verified, `RatFLTAddReplay.arithmetic,
    `GosperProdReplay.verified, `GosperProdReplay.arithmetic,
    `RatFLTPowReplay.verified, `RatFLTPowReplay.exportedNegative] do
    unless closure.contains n do throwError "actual PA certificate root missing: {n}"
    IO.println s!"PA ROOT {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected original raw dependency"
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual full original type"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
  IO.println s!"FULL EXACT DEFEQ true; FRESH TYPED LET true; OPAQUE SOURCE EXCLUSION true"
  IO.println (toJson rawDeps).compress
#print axioms RatApproxExact.exact

