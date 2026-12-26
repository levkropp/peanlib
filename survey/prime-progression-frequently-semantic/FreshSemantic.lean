import PrimeProgressSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option linter.deprecated false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env : Environment) (target : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n :: rest =>
    if n == target then true
    else if seen.contains n then sourceOccurs env target rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env target (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.frequently_atTop_modEq_one
  let eqName := `Peanlib.PrimeProgressSemantic.frequentlyEquivalence
  let coded := `Peanlib.PrimeProgressSemantic.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo equivalence) := env.find? eqName | throwError "equivalence unavailable"
  let some (.thmInfo witness) := env.find? coded | throwError "full PA native witness unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.PrimeProgressSemantic.RawFrequently) | throwError "full actual raw source type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.PrimeProgressSemantic.ArithmeticWitness)
  let .ok true := Kernel.isDefEq env {} equivType equivalence.type | throwError "complete raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "fresh complete raw equivalence typed assignment rejected"
  let eqDepsQueue := equivalence.type.getUsedConstants.toList ++ equivalence.value.getUsedConstants.toList
  let witnessQueue := witness.type.getUsedConstants.toList ++ witness.value.getUsedConstants.toList
  for forbidden in [`Nat.exists_prime_gt_modEq_one, `Nat.frequently_atTop_modEq_one, `Nat.infinite_setOfPred_prime_modEq_one, `Nat.infinite_setOf_prime_modEq_one] do
    if sourceOccurs env forbidden (eqDepsQueue ++ witnessQueue) then throwError "original raw source theorem proof occurs transitively"
  unless sourceOccurs env `PrimitiveFormal.fullDerivation witnessQueue do throwError "full unconditional formal PA proof missing"
  unless sourceOccurs env `PrimitiveFormal.exportedNegative witnessQueue do throwError "full PA export missing"
  unless sourceOccurs env `Peanlib.PrimeProgressExact.progression witnessQueue do throwError "actual native witness bridge missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms coded).map Name.toString
  unless codedDeps.isEmpty do throwError "coded target proof has nonempty axioms"
  IO.println (toJson (rawDeps,(eqDeps,codedDeps))).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.PrimeProgressSemantic.frequentlyEquivalence
#print axioms Peanlib.PrimeProgressSemantic.frequentlyToCoded
#print axioms Peanlib.PrimeProgressSemantic.codedToFrequently
#print axioms Peanlib.PrimeProgressSemantic.codedTarget
