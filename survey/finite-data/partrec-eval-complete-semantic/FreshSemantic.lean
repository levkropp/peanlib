import PartrecUnbounded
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
  let src := `Nat.Partrec.Code.evaln_complete
  let eqName := `Peanlib.PartrecEval.closedComplete
  let target := `Peanlib.PartrecEval.codedComplete
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  unless raw.levelParams.length=eq.levelParams.length do throwError "raw universe count differs"
  let levels:=raw.levelParams.map Level.param
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.PartrecEval.RawComplete levels) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.PartrecEval.CompleteTarget)
  let eqType:=eq.type.instantiateLevelParams eq.levelParams levels
  let .ok true := Kernel.isDefEq env {} equivType eqType | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName levels) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src eq.value.getUsedConstants.toList then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded projection not choice-free"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.PartrecEval.closedComplete
#print axioms Peanlib.PartrecEval.codedComplete
#print axioms Peanlib.PartrecEval.rawToCodedComplete
#print axioms Peanlib.PartrecEval.codedToRawComplete

#print axioms Peanlib.PartrecEval.nativeSoundTree
#print axioms Peanlib.PartrecEval.nativeCompleteTree
#print axioms Peanlib.PartrecEval.freeNative
#print axioms Peanlib.PartrecEval.oldCert
#print axioms Peanlib.PartrecEval.freeBounded
