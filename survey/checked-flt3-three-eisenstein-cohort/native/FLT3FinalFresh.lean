import FLT3FinalExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremThree
  let proof := `Peanlib.FLT3FinalExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved proof missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source proof used transitively"
    if let some d := env.find? name then
      queue := queue ++ d.type.getUsedConstants
      if let some value := d.value? (allowOpaque := true) then
        queue := queue ++ value.getUsedConstants
  for need in #[`EisensteinOldReductionLinked.paProof,
      `EisensteinCoprimeLinked.paProof,
      `EisensteinSignBaseLinked.paProof,
      `Peanlib.EisensteinSignBaseFormal.fullDerivation,
      `EisensteinResidueLinked.paProof,
      `EisensteinLambdaFourLinked.paProof,
      `EisensteinDomainLinked.paProof,
      `EisensteinCubeGraphLinked.paProof,
      `EisensteinLambdaPrimeLinked.paProof,
      `EisensteinLambdaGraphLinked.paProof,
      `Peanlib.EisensteinLambdaGraphFormal.fullDerivation,
      `EisensteinRotationLinked.paProof,
      `Replay.paProof,
      `EisensteinNormLinked.paProof,
      `EisensteinGcdLinked.paProof,
      `Peanlib.EisensteinGcdFormal.fullDerivation,
      `EisensteinGcdAppsLinked.paProof,
      `Peanlib.EisensteinGcdAppsFormal.fullDerivation,
      `EisensteinRotationSolutionLinked.paProof,
      `Peanlib.EisensteinRotationSolutionFormal.fullDerivation,
      `EisensteinFactorizationLinked.paProof,
      `EisensteinSetupLinked.paProof,
      `Peanlib.EisensteinSetupFormal.fullDerivation,
      `EisensteinReductionBaseLinked.paProof,
      `Peanlib.EisensteinReductionBaseFormal.fullDerivation,
      `EisensteinLambdaFactorLinked.paProof,
      `EisensteinReductionLinked.paProof,
      `Peanlib.EisensteinReductionFormal.fullDerivation,
      `EisensteinFactorPairLinked.paProof,
      `EisensteinReducedCoprimeLinked.paProof,
      `Peanlib.EisensteinReducedCoprimeFormal.fullDerivation,
      `EisensteinCubeAlgebraLinked.paProof,
      `Peanlib.EisensteinCubeAlgebraFormal.fullDerivation,
      `EisensteinNormDescentLinked.paProof,
      `EisensteinReduceLinked.paProof,
      `Peanlib.EisensteinReduceFormal.fullDerivation,
      `EisensteinSetupReduceLinked.paProof,
      `Peanlib.EisensteinSetupReduceFormal.fullDerivation,
      `EisensteinCubeMainLinked.paProof,
      `Peanlib.EisensteinCubeMainFormal.fullDerivation,
      `EisensteinCubeunitLinked.paProof,
      `Peanlib.EisensteinCubeunitFormal.fullDerivation,
      `EisensteinLinearLinked.paProof,
      `Peanlib.EisensteinLinearFormal.fullDerivation,
      `EisensteinExtractBasesLinked.paProof,
      `Peanlib.EisensteinExtractBasesFormal.fullDerivation,
      `EisensteinCubeNineLinked.paProof,
      `EisensteinSignLinked.paProof,
      `Peanlib.EisensteinSignFormal.fullDerivation,
      `EisensteinSignSolutionLinked.paProof,
      `Peanlib.EisensteinSignSolutionFormal.fullDerivation,
      `EisensteinFinishExistsLinked.paProof,
      `Peanlib.EisensteinFinishExistsFormal.fullDerivation,
      `EisensteinReducedStepLinked.paProof,
      `Peanlib.EisensteinReducedStepFormal.fullDerivation,
      `EisensteinOneStepLinked.paProof,
      `Peanlib.EisensteinOneStepFormal.fullDerivation,
      `EisensteinInductionLinked.paProof,
      `Peanlib.EisensteinInductionFormal.fullDerivation,
      `EisensteinHBridgeLinked.paProof,
      `Peanlib.EisensteinHBridgeFormal.fullDerivation,
      `EisensteinFLTThreeLinked.paProof,
      `Peanlib.EisensteinFLTThreeFormal.fullDerivation,
      `Peanlib.EisensteinFLTThreeFormal.exportedNegative] do
    unless visited.contains need do throwError "actual PA proof lineage missing: {need}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  unless rawDeps == #[`propext] do throwError "unexpected raw source type axiom dependencies {rawDeps}"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  logInfo m!"fresh raw typed assignment accepted; source theorem absent transitively"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
#print axioms Peanlib.FLT3FinalExact.exact
