import FourMulExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.isCyclic_units_four_mul_iff
  let proof := `Peanlib.FourMulExact.exactSource
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  let mut components : Std.HashSet Name := {}
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    if n == source then throwError "original source transitively used"
    if n == `Peanlib.FourCyclicIsoFormal.exportedNegative then exportReached := true
    if n == `CompositeCyclicIsoReplay.paProof || n == `CompositeCyclicIsoCompositeLinked_orders.paProof || n == `CompositeCyclicIsoCompositeLinked_three.paProof || n == `CompositeCyclicIsoCompositeLinked_uniq.paProof || n == `CompositeCyclicIsoCompositeLinked_unit.paProof || n == `CompositeCyclicIsoCompositeLinked_strong.paProof || n == `FourCyclicIsoFourCyclicLinked_zero.paProof || n == `FourCyclicIsoFourCyclicLinked_fixed.paProof || n == `FourCyclicIsoFourCyclicLinked_three8.paProof || n == `FourCyclicIsoFourCyclicLinked_generic.paProof || n == `FourCyclicIsoFourCyclicLinked_eight.paProof || n == `FourCyclicIsoFourCyclicLinked_fourneg.paProof || n == `FourCyclicIsoFourCyclicLinked_terminal.paProof || n == `Peanlib.FourCyclicIsoFormal.fullDerivation then components := components.insert n
    if let some d := env.find? n then
      queue := queue ++ d.type.getUsedConstants
      if let some v := d.value? (allowOpaque := true) then
        queue := queue ++ v.getUsedConstants
  unless components.size == 14 do throwError "missing actual formal component PA derivation"
  unless exportReached do throwError "actual PA export absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "raw typed assignment failed"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}; opaque-inclusive source absent; PA export reached; visited {visited.size}"
