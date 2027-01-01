import GosperStepExact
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
  let pbase := Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0
  let source := Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_trick"
  unless source.toString == "_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic.0.gosper_trick" do throwError "exact private numeric source identity mismatch"
  let proof := `Peanlib.GosperStepExact.exactStep
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [source, Name.str pbase "gosper_catalan_sub_eq_central_binom_div", `Nat.succ_dvd_centralBinom, `Peanlib.GosperEndExact.exactEndpoint, `Peanlib.GosperEndExact.endLawAll, `Nat.succ_mul_catalan_eq_centralBinom, `Nat.catalan_eq_centralBinom_div, `Peanlib.ScopeListSum.endConvert, `Peanlib.ScopeListSum.codedEndToRaw, `Peanlib.ScopeListSum.endEquivalent, `Peanlib.ScopeListSum.stepConvert, `Peanlib.ScopeListSum.codedStepToRaw, `Peanlib.ScopeListSum.rawStepToCoded, `Peanlib.ScopeListSum.stepEquivalent, `succ_mul_catalan_eq_centralBinom, `catalan_eq_centralBinom_div] do
    if closure.contains forbidden then throwError "opaque-inclusive original or old classical proof used: {forbidden}"
  for n in [`Replay.verified, `Replay.exportedNegative, `RatFLTAddReplay.verified, `RatFLTAddReplay.arithmetic, `GosperProdReplay.verified, `GosperProdReplay.arithmetic, `GosperWitnessReplay.verified, `GosperWitnessReplay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.GosperStepExact.exactStep




