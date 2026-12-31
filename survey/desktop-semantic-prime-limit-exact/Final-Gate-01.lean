import PrimeLimitExact
import Lean.Util.CollectAxioms
open Lean Elab Command

partial def exactDependencyClosure (env:Environment) (todo:List Name) (seen:NameSet := {}) : NameSet :=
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
  let source := `Nat.tendsto_primeCounting
  let proof := `Peanlib.SemanticUpgrade.PrimeLimit.exactInclusive
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure:=exactDependencyClosure env [proof]
  for forbidden in [source, `Nat.tendsto_primeCounting', `Nat.tendsto_primeCounting, `Nat.surjective_primeCounting', `Nat.surjective_primeCounting, `Nat.monotone_primeCounting', `Nat.monotone_primeCounting, `Filter.tendsto_atTop_atTop, `Peanlib.PrimeLimitSemantic.semanticBelow, `Peanlib.PrimeLimitSemantic.semanticInclusive, `Peanlib.PrimeLimitSemantic.codedBelowToRaw, `Peanlib.PrimeLimitSemantic.codedInclusiveToRaw] do
    if closure.contains forbidden then throwError "opaque-inclusive original or classical proof used: {forbidden}"
  for n in [`Replay.verified,`Replay.exportedNegative, `PrimeLimitSurjReplay.verified,`PrimeLimitSurjReplay.exportedNegative,`PrimeLimitFacReplay.verified,`PrimeLimitFacReplay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let lv:=raw.levelParams.map Level.param
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency report mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.SemanticUpgrade.PrimeLimit.exactInclusive