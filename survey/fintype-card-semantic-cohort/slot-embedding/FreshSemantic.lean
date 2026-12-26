import ClosedFintypeCardSemantic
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
        | some c=>c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
def checkOne (src rawName codedName eqName target:Name) : TermElabM Unit := do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  unless raw.levelParams.length==2 && eq.levelParams.length==2 do throwError "source universe arity mismatch"
  let lev := [Level.param `u,Level.param `v]
  let rawTy:=raw.type.instantiateLevelParams raw.levelParams lev
  let eqLev:=eq.levelParams.map Level.param
  let eqTy:=eq.type.instantiateLevelParams eq.levelParams eqLev
  let .ok true := Kernel.isDefEq env {} rawTy (mkConst rawName lev) | throwError "raw type mismatch for {src}"
  let equivType:=mkApp2 (mkConst ``Iff) rawTy (mkConst codedName)
  let .ok true := Kernel.isDefEq env {} equivType eqTy | throwError "raw equivalence type mismatch {src}"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName eqLev) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected {src}"
  if sourceOccurs env src (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) then throwError "source proof occurs transitively {src}"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  unless rawDeps.all (fun x=>x=="propext" || x=="Quot.sound" || x=="Classical.choice") do throwError "unexpected source type dependency"
  unless eqDeps.size==3 && eqDeps.contains "propext" && eqDeps.contains "Quot.sound" && eqDeps.contains "Classical.choice" do throwError "unexpected semantic bridge dependency"
  IO.println src
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"



run_cmd liftTermElabM do
  checkOne `Fintype.card_le_of_embedding `Peanlib.FintypeCardSemantic.RawEmbed `Peanlib.FintypeCardSemantic.CodedInj `Peanlib.FintypeCardSemantic.closedEmbedEquiv `Peanlib.FintypeCardSemantic.codedInjTarget
#print axioms Peanlib.FintypeCardSemantic.rawEmbedToCoded
#print axioms Peanlib.FintypeCardSemantic.codedEmbedToRaw
#print axioms Peanlib.FintypeCardSemantic.closedEmbedEquiv
#print axioms Peanlib.FintypeCardSemantic.codedInjTarget
