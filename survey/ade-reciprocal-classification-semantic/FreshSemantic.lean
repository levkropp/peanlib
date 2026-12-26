import ADEOriginalEquiv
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
  let src := `ADEInequality.classification
  let eqName := `Peanlib.ADEClassSemantic.closedSemanticEquivalence
  let rawTo := `Peanlib.ADEClassSemantic.rawToCoded
  let codeTo := `Peanlib.ADEClassSemantic.codedToRaw
  let target := `Peanlib.ADEClassSemantic.codedTarget
  let coded := mkConst `Peanlib.ADEClassSemantic.Coded
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo equ) := env.find? eqName | throwError "equivalence unavailable"
  let some (.thmInfo forward) := env.find? rawTo | throwError "forward proof missing"
  let some (.thmInfo reverse) := env.find? codeTo | throwError "reverse proof missing"
  let some (.thmInfo tgt) := env.find? target | throwError "target proof missing"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.ADEClassSemantic.Raw) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type coded
  let .ok true := Kernel.isDefEq env {} equivType equ.type | throwError "raw equivalence type mismatch"
  let ftype:=Expr.forallE `_raw raw.type coded .default
  let rtype:=Expr.forallE `_coded coded raw.type .default
  let .ok true := Kernel.isDefEq env {} ftype forward.type | throwError "forward type mismatch"
  let .ok true := Kernel.isDefEq env {} rtype reverse.type | throwError "reverse type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  let .ok _ := Kernel.check env {} (Expr.letE `checkedForward ftype (mkConst rawTo) (.bvar 0) false) | throwError "raw forward typed assignment rejected"
  let .ok _ := Kernel.check env {} (Expr.letE `checkedReverse rtype (mkConst codeTo) (.bvar 0) false) | throwError "raw reverse typed assignment rejected"
  for d in [equ.value,forward.value,reverse.value,tgt.value] do
    if sourceOccurs env src d.getUsedConstants.toList then throwError "original source proof occurs transitively"
  unless sourceOccurs env `Replay.exportedNegative tgt.value.getUsedConstants.toList do throwError "actual PA export unreachable"
  unless sourceOccurs env `Replay.verified tgt.value.getUsedConstants.toList do throwError "actual PA verifier proof unreachable"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let fDeps:=(← collectAxioms rawTo).map Name.toString
  let rDeps:=(← collectAxioms codeTo).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in [eqName,rawTo,codeTo] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "unexpected host trust: {ax}"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println ("direction trust "++(toJson (fDeps,rDeps)).compress)
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "fresh raw-to-coded and coded-to-raw typed assignments accepted; source theorem absent transitively; PA proof reached"
#print axioms Peanlib.ADEClassSemantic.rawToCoded
#print axioms Peanlib.ADEClassSemantic.codedToRaw
#print axioms Peanlib.ADEClassSemantic.closedSemanticEquivalence
#print axioms Peanlib.ADEClassSemantic.codedTarget
