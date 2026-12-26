import JacobiSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `jacobiSym.quadratic_reciprocity
  let semantic := `Peanlib.JacobiSemantic.rawProof
  let coded := `Peanlib.JacobiNative.codedProof
  let equivalence := `Peanlib.JacobiSemantic.closedSemanticEquivalence
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  let some (.thmInfo saved) := env.find? semantic | throwError "missing native proof"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "raw source type mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.JacobiSemantic.rawTarget) | throwError "raw target full type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst semantic) (.bvar 0) false) | throwError "raw typed assignment rejected"
  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"
  let mut queue := #[semantic,coded,equivalence]
  let mut seen : Std.HashSet Name := {}
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == source || n == `jacobiSym.quadratic_reciprocity' || n == `legendreSym.quadratic_reciprocity then throwError "original reciprocity source theorem used transitively"
    if let some decl := env.find? n then
      queue := queue ++ decl.type.getUsedConstants
      if let some value := decl.value? (allowOpaque := true) then queue := queue ++ value.getUsedConstants
  let sourceOccurs := seen.contains source
  if sourceOccurs then throwError "source occurs transitively"
  for n in #[`Peanlib.JacobiLinks.exportedNegative,`Peanlib.JacobiLinks.fullDerivation,`JacobiFullLinked.paProof,`JacobiPrimeListLinked.paProof,
      `Peanlib.QRLinks.fullDerivation,`QRGaussLinked.paProof,`QREisensteinLinked.paProof,`QRFloorClosedLinked.paProof,`QRTerminalLinked.paProof,
      `Peanlib.QuadraticLinks.fullDerivation,`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,
      `QuadraticInvariantLinked.paProof,`QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,
      `JacobiFactorProductLinked.exportedNegative,`JacobiFactorProductLinked.verified,
      `JacobiFactorPrimeLinked.exportedNegative,`JacobiFactorPrimeLinked.verified] do
    unless seen.contains n do throwError "missing actual PA component/witness provenance {n}"
  unless (← collectAxioms coded).isEmpty do throwError "coded proof axioms"
  unless (← collectAxioms `Peanlib.JacobiNative.codedTarget).isEmpty do throwError "coded target axioms"
  let mut rawDeps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless rawDeps.contains a do rawDeps := rawDeps.push a
  let equivDeps ← collectAxioms equivalence
  let codedDeps ← collectAxioms coded
  IO.println ((Json.arr #[toJson (rawDeps.map Name.toString),Json.arr #[toJson (equivDeps.map Name.toString),toJson (codedDeps.map Name.toString)]]).compress)
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.JacobiNative.codedTarget
#print axioms Peanlib.JacobiNative.codedProof
#print axioms Peanlib.JacobiSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiSemantic.rawToCoded
#print axioms Peanlib.JacobiSemantic.codedToRaw
#print axioms Peanlib.JacobiSemantic.rawProof
