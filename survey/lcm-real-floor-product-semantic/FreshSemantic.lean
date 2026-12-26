import LcmRealFloorSemantic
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
  let src := `Nat.lcmUpto_eq_prod_pow_floor
  let eqName := `Peanlib.LcmRealFloorSemantic.closedSemanticEquivalence
  let target := `Peanlib.LcmRealFloorSemantic.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.LcmRealFloorSemantic.Raw) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.LcmRealFloorSemantic.Coded)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src eq.value.getUsedConstants.toList then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let some (.thmInfo coded) := env.find? target | throwError "coded target missing"
  if sourceOccurs env src coded.value.getUsedConstants.toList then throwError "source proof occurs in coded target"
  unless sourceOccurs env `Replay.exportedNegative coded.value.getUsedConstants.toList do throwError "PA export missing from coded target"
  for direction in [`Peanlib.LcmRealFloorSemantic.rawToCoded,`Peanlib.LcmRealFloorSemantic.codedToRaw] do
    let some (.thmInfo dir) := env.find? direction | throwError "direction missing"
    if sourceOccurs env src dir.value.getUsedConstants.toList then throwError "source occurs in direction"
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.LcmRealFloorSemantic.closedSemanticEquivalence
#print axioms Peanlib.LcmRealFloorSemantic.codedTarget





#print axioms Peanlib.LcmRealFloorSemantic.rawToCoded
#print axioms Peanlib.LcmRealFloorSemantic.codedToRaw
