import FullClassExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.isCyclic_units_iff
  let proof := `Peanlib.FullClassExact.exactSource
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
    if n == `Peanlib.FullClassIsoFormal.exportedNegative then exportReached := true
    if n == `PrimitiveRootIsoReplay.paProof || n == `PrimitiveRootIsoPrimitiveEulerLinked.paProof || n == `PrimitiveRootIsoPrimitiveUnityLinked.paProof || n == `PrimitiveRootIsoPrimitiveOrdersLinked.paProof || n == `PrimitiveRootIsoPrimitiveLucasLinked.paProof || n == `PrimitiveRootIsoPrimitiveFLTLinked.paProof || n == `PrimitiveRootIsoPrimitivePPLinked.paProof || n == `PrimitiveRootIsoPrimitiveAllLinked.paProof || n == `PrimitiveRootIsoPrimitiveReachLinked.paProof || n == `Peanlib.PrimitiveRootIsoPrimitiveRootFormal.fullDerivation || n == `Peanlib.PrimePowerIsoFormal.fullDerivation || n == `PrimePowerIsoPrimePowerLinked_choose.paProof || n == `PrimePowerIsoPrimePowerLinked_countdvd.paProof || n == `PrimePowerIsoPrimePowerLinked_countmultiple.paProof || n == `PrimePowerIsoPrimePowerLinked_cpower.paProof || n == `PrimePowerIsoPrimePowerLinked_lift.paProof || n == `PrimePowerIsoPrimePowerLinked_order.paProof || n == `PrimePowerIsoPrimePowerLinked_ordnosmall.paProof || n == `PrimePowerIsoPrimePowerLinked_pascal.paProof || n == `PrimePowerIsoPrimePowerLinked_power.paProof || n == `PrimePowerIsoPrimePowerLinked_prefix.paProof || n == `PrimePowerIsoPrimePowerLinked_rank.paProof || n == `PrimePowerIsoPrimePowerLinked_rankbound.paProof || n == `PrimePowerIsoPrimePowerLinked_rankfinite.paProof || n == `PrimePowerIsoPrimePowerLinked_rankinj.paProof || n == `PrimePowerIsoPrimePowerLinked_rankmono.paProof || n == `PrimePowerIsoPrimePowerLinked_rankorder.paProof || n == `PrimePowerIsoPrimePowerLinked_term.paProof || n == `PrimePowerIsoPrimePowerLinked_terminal.paProof || n == `PrimePowerIsoPrimePowerLinked_totient.paProof || n == `PrimePowerIsoPrimePowerLinked_totientprime.paProof || n == `PrimePowerIsoPrimePowerLinked_totientval.paProof || n == `PrimePowerIsoPrimePowerLinked_unique.paProof || n == `Peanlib.OddClassIsoFormal.fullDerivation || n == `OddClassIsoCompositeLinked_three.paProof || n == `OddClassIsoCompositeLinked_uniq.paProof || n == `OddClassIsoCompositeLinked_unit.paProof || n == `OddClassIsoCompositeLinked_strong.paProof || n == `OddClassIsoOddClassLinked_expbound.paProof || n == `OddClassIsoOddClassLinked_forward.paProof || n == `OddClassIsoOddClassLinked_terminal.paProof || n == `Peanlib.FullClassIsoFormal.fullDerivation || n == `Peanlib.FullClassIsoFormal.derive_fourclass || n == `FullClassIsoFourCyclicLinked_zero.paProof || n == `FullClassIsoFourCyclicLinked_fixed.paProof || n == `FullClassIsoFourCyclicLinked_three8.paProof || n == `FullClassIsoFourCyclicLinked_generic.paProof || n == `FullClassIsoFourCyclicLinked_eight.paProof || n == `FullClassIsoFourCyclicLinked_fourneg.paProof || n == `FullClassIsoFourCyclicLinked_terminal.paProof || n == `FullClassIsoFullClassLinked_double.paProof || n == `FullClassIsoFullClassLinked_forward.paProof || n == `FullClassIsoFullClassLinked_backward.paProof || n == `FullClassIsoFullClassLinked_terminal.paProof then components := components.insert n
    if let some d := env.find? n then
      queue := queue ++ d.type.getUsedConstants
      if let some v := d.value? (allowOpaque := true) then
        queue := queue ++ v.getUsedConstants
  unless components.size == 54 do throwError "missing actual formal component PA derivation"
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
