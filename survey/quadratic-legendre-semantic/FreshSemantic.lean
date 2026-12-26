import LegendreSemanticProof
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
#check @legendreSym.eq_pow
#print axioms Peanlib.LegendreSemantic.codedProof
#print axioms Peanlib.LegendreSemantic.codedTarget
#print axioms Peanlib.LegendreSemantic.closedSemanticEquivalence
#print axioms Peanlib.LegendreSemantic.rawToCoded
#print axioms Peanlib.LegendreSemantic.codedToRaw
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `legendreSym.eq_pow
  let semantic := `Peanlib.LegendreSemantic.semantic_eq_pow
  let coded := `Peanlib.LegendreSemantic.codedProof
  let equivalence := `Peanlib.LegendreSemantic.closedSemanticEquivalence
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo saved) := env.find? semantic | throwError "semantic theorem missing"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "raw source type mismatch"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.LegendreSemantic.rawTarget) | throwError "raw target full type mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst semantic) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "raw typed assignment rejected"
  let mut q := #[semantic,coded,equivalence]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  let mut sourceOccurs := false
  while q.size > 0 do
    let name := q.back!
    q := q.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then sourceOccurs := true
    if name == `Peanlib.QuadraticLinks.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      q := q ++ decl.type.getUsedConstants
      if let some value := decl.value? (allowOpaque := true) then q := q ++ value.getUsedConstants
  if sourceOccurs then throwError "original source proof occurs transitively"
  for e in #[`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,`QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,`Peanlib.QuadraticLinks.fullDerivation] do
    unless visited.contains e do throwError "missing independently checked PA component {e}"
  unless exportReached do throwError "transitive actual PA export missing"
  unless (←collectAxioms coded).isEmpty do throwError "coded proof axioms"
  unless (←collectAxioms `Peanlib.LegendreSemantic.codedTarget).isEmpty do throwError "coded target axioms"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for a in ← collectAxioms c do
      unless deps.contains a do deps := deps.push a
  logInfo m!"SEMANTIC fresh raw type exact; raw typed assignment ACCEPTED; raw axioms {deps}; raw-facing {←collectAxioms semantic}; equivalence {←collectAxioms equivalence}; rawToCoded {←collectAxioms `Peanlib.LegendreSemantic.rawToCoded}; codedToRaw {←collectAxioms `Peanlib.LegendreSemantic.codedToRaw}; coded proof/target zero axioms; original source absent; PA export reached; visited {visited.size}"

  logInfo "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  let equivAxioms ← collectAxioms equivalence
  let codedAxioms ← collectAxioms coded
  logInfo (Json.arr #[toJson (deps.map Name.toString),Json.arr #[toJson (equivAxioms.map Name.toString),toJson (codedAxioms.map Name.toString)]]).compress
