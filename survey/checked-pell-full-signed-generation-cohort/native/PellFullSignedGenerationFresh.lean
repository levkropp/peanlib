import PellFullSignedGenerationExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`Pell.IsFundamental.eq_zpow_or_neg_zpow,`Peanlib.PellFullSignedGenerationExact.exact)]
  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "original missing {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "saved missing {proof}"
    let mut queue := #[proof]
    let mut visited : Std.HashSet Name := {}
    while queue.size > 0 do
      let n := queue.back!
      queue := queue.pop
      if visited.contains n then continue
      visited := visited.insert n
      for (s,_) in pairs do
        if n == s then throwError "original source proof used transitively: {n}"
      if let some d := env.find? n then
        queue := queue ++ d.type.getUsedConstants
        if let some value := d.value? (allowOpaque := true) then
          queue := queue ++ value.getUsedConstants
    let needs := #[`Peanlib.PellFullSignedGenerationCompleteFormal.fullDerivation, `Peanlib.PellFullSignedGenerationCompleteFormal.exportedNegative,
      `PellFullSignedGenerationCompleteLinked.paProof, `PellFullSignedGenerationLinked.paProof, `PellPositiveVariantReplay.paProof, `PellFundGenerationLinked.paProof, `PellFundGenerationStepLinked.paProof, `PellFundGenerationAdvanceLinked.paProof, `PellFundGenerationBaseLinked.paProof,
      `PellFundDescStepLinked.paProof, `PellFundDescNormLinked.paProof, `PellFundDescLtLinked.paProof, `PellFundDescCancelLinked.paProof, `PellFundDescForwardLinked.paProof, `PellFundInverseBasicReplay.paProof, `PellFundInverseOrderReplay.paProof,
      `Peanlib.PellPowerFormal.fullDerivation,
      
      `Replay.paProof,
      `PellPowerNormLinked.paProof,
      `PellPowerZeroLinked.paProof, `PellPowerPeelLinked.paProof, `PellPowerBetaAppendLinked.paProof, `PellPowerTraceExtendLinked.paProof, `PellPowerExtendLinked.paProof, `PellPowerBaseLinked.paProof,
      `PellPowerTotalLinked.paProof,
      `PellPowerUniqueLinked.paProof,
      `PellPowerSuccLinked.paProof,
      `PellPowerGraphLinked.paProof,
      `PellPowerInvariantLinked.paProof,
      `PellPowerXLinked.paProof,
      `PellPowerYLinked.paProof,
      `PellPowerTerminalLinked.paProof,
      `PellPowerAssocLinked.verified,
      `PellPowerAssocLinked.certificate,
      `PellPowerAssocLinked.target,
      `PellPriorReplay.verified,
      `PellPriorReplay.exportedNegative]
    for need in needs do
      unless visited.contains need do throwError "actual PA proof lineage missing: {need} for {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms: {proof}"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "exact source type mismatch"
    let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "actual fresh typed source assignment failed"
    logInfo m!"PELLRAW {source} {rawDeps}; actual fresh source absent transitively; full PA reached; visited {visited.size}"

#print axioms Peanlib.PellFullSignedGenerationExact.exact
