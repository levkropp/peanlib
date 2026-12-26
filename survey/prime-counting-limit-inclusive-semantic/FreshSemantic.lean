import PrimeLimitSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.tendsto_primeCounting
  let eqName := `Peanlib.PrimeLimitSemantic.semanticInclusive
  let target := `Peanlib.PrimeLimitSemantic.codedInclusiveTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.PrimeLimitSemantic.RawInclusive) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.PrimeLimitSemantic.Inclusive)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src eq.value.getUsedConstants.toList then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  for direction in [`Peanlib.PrimeLimitSemantic.rawInclusiveToCoded, `Peanlib.PrimeLimitSemantic.codedInclusiveToRaw] do
    let some decl := env.find? direction | throwError "missing semantic direction"
    if sourceOccurs env src (((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []) then throwError "source occurs in direction"
  let some (.thmInfo coded) := env.find? target | throwError "missing coded theorem"
  for root in [`Replay.exportedNegative,`Replay.verified] do
    unless sourceOccurs env root coded.value.getUsedConstants.toList do throwError "actual PA target proof not reached"
    unless sourceOccurs env root eq.value.getUsedConstants.toList do throwError "semantic theorem not linked to verified graph"
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected raw type dependency set"
  unless eqDeps.size == 3 && eqDeps.contains "propext" && eqDeps.contains "Classical.choice" && eqDeps.contains "Quot.sound" do throwError "unexpected semantic interpretation trust"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.PrimeLimitSemantic.semanticInclusive
#print axioms Peanlib.PrimeLimitSemantic.codedInclusiveTarget



#print axioms Peanlib.PrimeLimitSemantic.rawInclusiveToCoded
#print axioms Peanlib.PrimeLimitSemantic.codedInclusiveToRaw
