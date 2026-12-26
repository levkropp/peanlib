import GraphSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:={}) : Bool :=
  match todo with
  | []=>false
  | n::rest=>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next:=match env.find? n with
        | none=>[]
        | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.choose_lt_pow_div
  let eqName := `Peanlib.ChooseSemifield.strictEquivalence
  let target := `Peanlib.ChooseSemifield.codedStrict
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo equiv) := env.find? eqName | throwError "equivalence unavailable"
  let lev := [Level.param `u]
  let rawTy:=raw.type.instantiateLevelParams raw.levelParams lev
  let eqTy:=equiv.type.instantiateLevelParams equiv.levelParams lev
  let .ok true := Kernel.isDefEq env {} rawTy (mkConst `Peanlib.ChooseSemifield.RawStrict lev) | throwError "raw type mismatch"
  let equivType:=mkApp2 (mkConst ``Iff) rawTy (mkConst `Peanlib.ChooseSemifield.CodedStrict)
  let .ok true := Kernel.isDefEq env {} equivType eqTy | throwError "full raw equivalence mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName lev) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src [eqName,target,`Peanlib.ChooseSemifield.rawStrictToCoded,`Peanlib.ChooseSemifield.codedStrictToRaw] then throwError "source proof occurs transitively"
  for n in [`Peanlib.ChooseFormal.exportedNegative,`Peanlib.ChooseFormal.fullDerivation,`ChooseFallingLinked.paProof,`Replay.verified,`Replay.paProof] do
    unless sourceOccurs env n [target] do throwError "actual PA root absent"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.all (fun d=>d=="propext"||d=="Quot.sound"||d=="Classical.choice") do throwError "unexpected raw type dependencies"
  unless eqDeps.all (fun d=>d=="propext"||d=="Quot.sound"||d=="Classical.choice") do throwError "unexpected equivalence dependencies"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.ChooseSemifield.strictEquivalence
#print axioms Peanlib.ChooseSemifield.codedStrict
#print axioms Peanlib.ChooseSemifield.rawStrictToCoded
#print axioms Peanlib.ChooseSemifield.codedStrictToRaw

