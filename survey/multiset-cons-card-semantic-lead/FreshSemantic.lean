import MultisetConsCardSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:={}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next:=match env.find? n with
      | none=>[]
      | some c=>c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src:=`Multiset.card_cons
  let eqName:=`Peanlib.MultisetConsCardSemantic.closedSemanticEquivalence
  let target:=`Peanlib.MultisetConsCardSemantic.codedTarget
  let rawName:=`Peanlib.MultisetConsCardSemantic.RawConsCard
  let codedName:=`Peanlib.MultisetConsCardSemantic.CodedConsCard
  let .some (.thmInfo raw):=env.find? src | throwError "actual original theorem missing"
  let levels:=raw.levelParams.map Level.param
  let .ok true:=Kernel.isDefEq env {} raw.type (mkConst rawName levels) | throwError "full raw source mismatch"
  let .ok false:=Kernel.isDefEq env {} raw.type (mkConst codedName levels) | throwError "expected exact normalization frontier: raw and coded unexpectedly kernel-defeq"
  let eqType:=mkApp2 (mkConst ``Iff) raw.type (mkConst codedName levels)
  let .ok _:=Kernel.check env {} (Expr.letE `checked eqType (mkConst eqName levels) (.bvar 0) false) | throwError "fresh complete original raw equivalence rejected"
  for d in [eqName,target,`Peanlib.MultisetConsCardSemantic.rawToCoded,`Peanlib.MultisetConsCardSemantic.codedToRaw] do
    if sourceOccurs env src [d] then throwError "original source proof sourceOccurs transitively in {d}"
  unless sourceOccurs env `Replay.exportedNegative [target] do throwError "coded theorem does not use PA proof"
  let mut rawDeps:Array String:=#[]
  for d in raw.type.getUsedConstants do
    for ax in ← collectAxioms d do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps:=(← collectAxioms eqName).map Name.toString
  let codedDeps:=(← collectAxioms target).map Name.toString
  let fw:=(← collectAxioms `Peanlib.MultisetConsCardSemantic.rawToCoded).map Name.toString
  let bw:=(← collectAxioms `Peanlib.MultisetConsCardSemantic.codedToRaw).map Name.toString
  unless codedDeps.isEmpty do throwError "coded target not zero-axiom"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println (toJson (fw,bw)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "direct kernel defeq false; coded target reaches PA export"
#print axioms Peanlib.MultisetConsCardSemantic.closedSemanticEquivalence
#print axioms Peanlib.MultisetConsCardSemantic.rawToCoded
#print axioms Peanlib.MultisetConsCardSemantic.codedToRaw
#print axioms Peanlib.MultisetConsCardSemantic.codedTarget