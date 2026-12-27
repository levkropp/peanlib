import CopSemanticAll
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
  let src := `Nat.coprime_multiset_prod_right_iff
  let eqName := `Peanlib.CopSemanticAll.eqMR
  let target := `Peanlib.CopSemanticBase.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let lev := raw.levelParams.map Level.param
  unless raw.levelParams.length == eq.levelParams.length do throwError "raw/equivalence universe arity mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.CopSemanticAll.RawMR lev) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.CopSemanticBase.Coded)
  let .ok true := Kernel.isDefEq env {} equivType (eq.type.instantiateLevelParams eq.levelParams lev) | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName lev) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless sourceOccurs env `CopAux.exportedNegative (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) do throwError "actual PA append/symmetry support not reached"
  unless sourceOccurs env `CopAux.verified (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) do throwError "actual PA support verification not reached"
  let some (.thmInfo coded) := env.find? target | throwError "actual coded theorem missing"
  unless sourceOccurs env `Replay.exportedNegative (coded.value.getUsedConstants.toList) do throwError "actual PA formula not reached through coded theorem"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.CopSemanticAll.eqMR
#print axioms Peanlib.CopSemanticBase.codedTarget
#print axioms Peanlib.CopSemanticAll.rawMRToCoded
#print axioms Peanlib.CopSemanticAll.codedToRawMR
