import CarmLargeTotientSemantic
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
        | some c => c.type.getUsedConstants.toList ++ (c.value? (allowOpaque := true) |>.map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `ArithmeticFunction.two_mul_carmichael_two_pow_of_three_le_eq_totient
  let eqName := `Peanlib.CarmLargeTotientSemantic.semantic
  let target := `Peanlib.CarmLargeTotientSemantic.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.CarmLargeTotientSemantic.Raw) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.CarmLargeTotientSemantic.Coded)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw full equivalence mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  let roots := [eqName,target,`Peanlib.CarmLargeTotientSemantic.rawToCoded,`Peanlib.CarmLargeTotientSemantic.codedToRaw]
  if sourceOccurs env src roots then throwError "source proof occurs transitively"
  for n in [`Peanlib.CarmLargeTotientFormal.exportedNegative,`Peanlib.CarmLargeTotientFormal.fullDerivation,`CarmLargeTotientLinked.paProof,`Peanlib.CarmTwoFormal.fullDerivation,`Replay.paProof,`CarmEulerLinked.paProof,`CarmEulerProjectLinked.paProof,`CarmTwoOrder.paProof,`CarmTwoProject.paProof,`CarmTwoComplete.paProof] do
    unless sourceOccurs env n [target] do throwError "closed coded PA lineage missing: {n}"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected raw type dependency set"
  unless eqDeps.size == 3 && eqDeps.contains "propext" && eqDeps.contains "Classical.choice" && eqDeps.contains "Quot.sound" do throwError "unexpected semantic interpretation trust"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.CarmLargeTotientSemantic.semantic
#print axioms Peanlib.CarmLargeTotientSemantic.codedTarget
#print axioms Peanlib.CarmLargeTotientSemantic.rawToCoded
#print axioms Peanlib.CarmLargeTotientSemantic.codedToRaw

