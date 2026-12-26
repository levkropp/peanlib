import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `jacobiSym.mul_left
  let semantic := `Peanlib.JacobiSignedSemantic.rawProof
  let coded := `Peanlib.JacobiSignedNative.codedProof
  let equivalence := `Peanlib.JacobiSignedSemantic.closedSemanticEquivalence
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  let some (.thmInfo saved) := env.find? semantic | throwError "missing proof"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "raw full type mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.JacobiSignedSemantic.rawTarget) | throwError "raw target mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst semantic) (.bvar 0) false) | throwError "raw typed assignment rejected"
  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"
  let mut queue := #[semantic,coded,equivalence]
  let mut seen : Std.HashSet Name := {}
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == source then throwError "original source theorem used transitively"
    if let some decl := env.find? n then
      queue := queue ++ decl.type.getUsedConstants
      if let some value := decl.value? (allowOpaque := true) then queue := queue ++ value.getUsedConstants
  let sourceOccurs := seen.contains source
  if sourceOccurs then throwError "source occurs"
  for n in #[`Peanlib.JacobiSignedLinks.fullDerivation,`Peanlib.JacobiSignedLinks.exportedNegative,`JacobiSignedLinked.paProof,
    `Peanlib.LegendreSignedLinks.fullDerivation,`LegendreSignedLinked.paProof,
    `Peanlib.QuadraticLinks.fullDerivation,`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,
    `QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,`JacobiFactorProductLinked.exportedNegative,`JacobiFactorProductLinked.verified,`JacobiFactorPrimeLinked.exportedNegative,`JacobiFactorPrimeLinked.verified] do
    unless seen.contains n do throwError "missing exact PA provenance {n}"
  unless (← collectAxioms coded).isEmpty do throwError "coded proof axioms"
  unless (← collectAxioms `Peanlib.JacobiSignedNative.codedTarget).isEmpty do throwError "coded target axioms"
  let mut rawDeps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless rawDeps.contains a do rawDeps := rawDeps.push a
  let equivDeps ← collectAxioms equivalence
  let codedDeps ← collectAxioms coded
  IO.println ((Json.arr #[toJson (rawDeps.map Name.toString),Json.arr #[toJson (equivDeps.map Name.toString),toJson (codedDeps.map Name.toString)]]).compress)
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.JacobiSignedNative.codedTarget
#print axioms Peanlib.JacobiSignedNative.codedProof
#print axioms Peanlib.JacobiSignedSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiSignedSemantic.rawToCoded
#print axioms Peanlib.JacobiSignedSemantic.codedToRaw
#print axioms Peanlib.JacobiSignedSemantic.rawProof
