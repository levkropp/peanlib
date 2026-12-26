import LegendreSuppSemantic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `legendreSym.at_neg_two
  let semantic := `Peanlib.LegendreSuppSemantic.negTwoRawProof
  let coded := `Peanlib.JacobiSuppNative.negTwoPrimeProof
  let equivalence := `Peanlib.LegendreSuppSemantic.negTwoEquivalence
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  let some (.thmInfo saved) := env.find? semantic | throwError "missing proof"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "raw full type mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.LegendreSuppSemantic.negTwoRawTarget) | throwError "raw target mismatch"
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
  for n in #[`Peanlib.JacobiSuppLinks.fullDerivation,`Peanlib.JacobiSuppLinks.exportedNegative,`JacobiSuppLinked.paProof,
    `Peanlib.QRTwoLinks.fullDerivation,`QRTwoLinked.paProof,`Peanlib.QRNegTwoLinks.fullDerivation,`QRNegTwoLinked.paProof,`QRGaussLinked.paProof,
    `Peanlib.QuadraticLinks.fullDerivation,`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,
    `QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof] do
    unless seen.contains n do throwError "missing exact PA provenance {n}"
  unless (← collectAxioms coded).isEmpty do throwError "coded proof axioms"
  unless (← collectAxioms `Peanlib.JacobiSuppNative.negTwoPrimeTarget).isEmpty do throwError "coded target axioms"
  let mut rawDeps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless rawDeps.contains a do rawDeps := rawDeps.push a
  let equivDeps ← collectAxioms equivalence
  let codedDeps ← collectAxioms coded
  IO.println ((Json.arr #[toJson (rawDeps.map Name.toString),Json.arr #[toJson (equivDeps.map Name.toString),toJson (codedDeps.map Name.toString)]]).compress)
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.JacobiSuppNative.negTwoPrimeTarget
#print axioms Peanlib.JacobiSuppNative.negTwoPrimeProof
#print axioms Peanlib.LegendreSuppSemantic.negTwoEquivalence
#print axioms Peanlib.LegendreSuppSemantic.negTwoRawToCoded
#print axioms Peanlib.LegendreSuppSemantic.negTwoCodedToRaw
#print axioms Peanlib.LegendreSuppSemantic.negTwoRawProof
