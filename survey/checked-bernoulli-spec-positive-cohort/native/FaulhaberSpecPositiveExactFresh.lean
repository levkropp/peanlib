import FaulhaberSpecPositiveExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`bernoulli'_spec,`Peanlib.FaulhaberSpecPositiveExact.spec),(`bernoulli'_spec',`Peanlib.FaulhaberSpecPositiveExact.anti)]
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
      if n == `bernoulli'_spec || n == `bernoulli'_spec' || n == `bernoulli_spec' then throwError "original spec source occurs transitively {n}"
      for (s,_) in pairs do
        if n == s then throwError "actual original source occurs transitively {n}"
      if let some d := env.find? n then
        queue := queue ++ d.type.getUsedConstants
        if let some value := d.value? (allowOpaque := true) then
          queue := queue ++ value.getUsedConstants
    let needs := #[`BernCoeffTotalLinked.paProof,
      `BernCoeffTotalLinked.target,
      `BernTermTotalLinked.paProof,
      `BernTermTotalLinked.target,
      `Peanlib.BernTermTotalFormal.fullDerivation,
      `BernEmptyLinked.paProof,
      `BernEmptyLinked.target,
      `BernSnocLinked.paProof,
      `BernSnocLinked.target,
      `BernFoldTotalLinked.paProof,
      `BernFoldTotalLinked.target,
      `Peanlib.BernFoldTotalFormal.fullDerivation,
      `BernRowTotalLinked.paProof,
      `BernRowTotalLinked.target,
      `Peanlib.BernRowTotalFormal.fullDerivation,
      `BernPrefixFLinked.paProof,
      `BernPrefixFLinked.target,
      `BernSumFLinked.paProof,
      `BernSumFLinked.target,
      `Peanlib.BernSumFFormal.fullDerivation,
      `BernRowFLinked.paProof,
      `BernRowFLinked.target,
      `Peanlib.BernRowFFormal.fullDerivation,
      `BernTraceLinked.paProof,
      `BernTraceLinked.target,
      `Peanlib.BernTraceFormal.fullDerivation,
      `BernTotalLinked.paProof,
      `BernTotalLinked.target,
      `Peanlib.BernTotalFormal.fullDerivation,
      `Replay.paProof,
      `Replay.target,
      `BernTermUniqueLinked.paProof,
      `BernTermUniqueLinked.target,
      `Peanlib.BernTermUniqueFormal.fullDerivation,
      `BernZeroLinked.paProof,
      `BernZeroLinked.target,
      `BernPeelLinked.paProof,
      `BernPeelLinked.target,
      `BernFoldUniqueLinked.paProof,
      `BernFoldUniqueLinked.target,
      `Peanlib.BernFoldUniqueFormal.fullDerivation,
      `BernRowUniqueLinked.paProof,
      `BernRowUniqueLinked.target,
      `Peanlib.BernRowUniqueFormal.fullDerivation,
      `BernAgreeLinked.paProof,
      `BernAgreeLinked.target,
      `Peanlib.BernAgreeFormal.fullDerivation,
      `BernUniqueLinked.paProof,
      `BernUniqueLinked.target,
      `Peanlib.BernUniqueFormal.fullDerivation,
      `BernRestrictLinked.paProof,
      `BernRestrictLinked.target,
      `BernCellLinked.paProof,
      `BernCellLinked.target,
      `Peanlib.BernCellFormal.fullDerivation,
      `BernQuotLinked.paProof,
      `BernQuotLinked.target,
      `BernScaleLinked.paProof,
      `BernScaleLinked.target,
      `Peanlib.BernScaleFormal.fullDerivation,
      `BernAdjacentLinked.paProof,
      `BernAdjacentLinked.target,
      `BernReadyLinked.paProof,
      `BernReadyLinked.target,
      `Peanlib.BernReadyFormal.fullDerivation,
      `BernFinalLinked.paProof,
      `BernFinalLinked.target,
      `Peanlib.BernFinalFormal.fullDerivation,
      `FaulWtermTotalLinked.paProof,
      `FaulWtermTotalLinked.target,
      `FaulBaseTotalLinked.paProof,
      `FaulBaseTotalLinked.target,
      `Peanlib.FaulBaseTotalFormal.fullDerivation,
      `FaulWtermValueLinked.paProof,
      `FaulWtermValueLinked.target,
      `Peanlib.FaulWtermValueFormal.fullDerivation,
      `FaulUniformCellLinked.paProof,
      `FaulUniformCellLinked.target,
      `Peanlib.FaulUniformCellFormal.fullDerivation,
      `FaulUniformTransportLinked.paProof,
      `FaulUniformTransportLinked.target,
      `FaulUniformSumEqLinked.paProof,
      `FaulUniformSumEqLinked.target,
      `Peanlib.FaulUniformSumEqFormal.fullDerivation,
      `FaulWeightScaleCellLinked.paProof,
      `FaulWeightScaleCellLinked.target,
      `Peanlib.FaulWeightScaleCellFormal.fullDerivation,
      `FaulWeightLastLinked.paProof,
      `FaulWeightLastLinked.target,
      `Peanlib.FaulWeightLastFormal.fullDerivation,
      `FaulWeightScaleFoldLinked.paProof,
      `FaulWeightScaleFoldLinked.target,
      `FaulWeightedConvolutionLinked.paProof,
      `FaulWeightedConvolutionLinked.target,
      `Peanlib.FaulWeightedConvolutionFormal.fullDerivation,
      `FaulUniformConvolutionStepLinked.paProof,
      `FaulUniformConvolutionStepLinked.target,
      `Peanlib.FaulUniformConvolutionStepFormal.fullDerivation,
      `FaulUniformConvolutionLinked.paProof,
      `FaulUniformConvolutionLinked.target,
      `Peanlib.FaulUniformConvolutionFormal.fullDerivation,
      `FaulUniformBundleTotalLinked.paProof,
      `FaulUniformBundleTotalLinked.target,
      `Peanlib.FaulUniformBundleTotalFormal.fullDerivation,
      `FaulUniformTotalLinked.paProof,
      `FaulUniformTotalLinked.target,
      `FaulUniformConvProjectLinked.paProof,
      `FaulUniformConvProjectLinked.target,
      `FaulNatChooseSymmOfEqAddLinked.paProof,
      `FaulNatChooseSymmOfEqAddLinked.target,
      `FaulSpecCoefficientsLinked.paProof,
      `FaulSpecCoefficientsLinked.target,
      `Peanlib.FaulSpecCoefficientsFormal.fullDerivation,
      `FaulSpecPositiveGraphLinked.paProof,
      `FaulSpecPositiveGraphLinked.target,
      `Peanlib.FaulSpecPositiveGraphFormal.fullDerivation,
      `FaulCompleteSpecPositiveLinked.paProof,
      `FaulCompleteSpecPositiveLinked.target,
      `Peanlib.FaulCompleteSpecPositiveFormal.fullDerivation,
      `Peanlib.FaulCompleteSpecPositiveFormal.exportedNegative,
      `BernRatPriorReplay.verified,
      `BernRatPriorReplay.target,
      `BernRatPriorReplay.certificate,
      `BernRatPriorReplay.arithmetic,
      `RatCFPriorReplay.verified,
      `RatCFPriorReplay.target,
      `RatCFPriorReplay.certificate,
      `RatCFPriorReplay.arithmetic]
    for need in needs do
      unless visited.contains need do throwError "actual PA proof lineage missing: {need}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "exact source type mismatch"
    let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "actual fresh typed source assignment failed"
    logInfo m!"BERNRAW {source} {rawDeps}; actual fresh source absent transitively; full PA reached; visited {visited.size}; components 45"
#print axioms Peanlib.FaulhaberSpecPositiveExact.spec
#print axioms Peanlib.FaulhaberSpecPositiveExact.anti
