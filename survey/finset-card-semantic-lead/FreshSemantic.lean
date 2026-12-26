import ClosedFinsetCardSemantic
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
        | some c=> c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Finset.card_le_card
  let eqName := `Peanlib.FinsetCardSemantic.closedSemanticEquivalence
  let target := `Peanlib.FinsetCardSemantic.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let lev := [Level.param `u]
  let rawTy:=raw.type.instantiateLevelParams raw.levelParams lev
  let eqTy:=eq.type.instantiateLevelParams eq.levelParams lev
  let .ok true := Kernel.isDefEq env {} rawTy (mkConst `Peanlib.FinsetCardSemantic.RawCard lev) | throwError "raw type mismatch"
  let equivType:=mkApp2 (mkConst ``Iff) rawTy (mkConst `Peanlib.FinsetCardSemantic.CodedCard)
  let .ok true := Kernel.isDefEq env {} equivType eqTy | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName lev) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.size==3 && rawDeps.contains "propext" && rawDeps.contains "Quot.sound" && rawDeps.contains "Classical.choice" do throwError "unexpected raw type dependency set"
  unless eqDeps.size==3 && eqDeps.contains "propext" && eqDeps.contains "Quot.sound" && eqDeps.contains "Classical.choice" do throwError "unexpected equivalence dependency set"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.FinsetCardSemantic.rawToCoded
#print axioms Peanlib.FinsetCardSemantic.codedToRaw
#print axioms Peanlib.FinsetCardSemantic.codedTarget

