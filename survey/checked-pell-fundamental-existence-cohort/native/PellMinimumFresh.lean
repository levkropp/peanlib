import PellMinimumExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`Pell.IsFundamental.exists_of_not_isSquare,`Peanlib.PellMinimumExact.exactFund),(`Pell.Solution₁.exists_pos_of_not_isSquare,`Peanlib.PellMinimumExact.exactPos),(`Pell.Solution₁.exists_nontrivial_of_not_isSquare,`Peanlib.PellMinimumExact.exactNontrivial)]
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
        if n == s then throwError "actual original source occurs transitively {n}"
      if let some d := env.find? n then
        queue := queue ++ d.type.getUsedConstants
        if let some value := d.value? (allowOpaque := true) then
          queue := queue ++ value.getUsedConstants
    let needs := #[`Replay.paProof,
      `Replay.target,
      `PellApproxPowerLinked.paProof,
      `PellApproxPowerLinked.target,
      `PellApproxIstrictLinked.paProof,
      `PellApproxIstrictLinked.target,
      `PellApproxIuniqueLinked.paProof,
      `PellApproxIuniqueLinked.target,
      `PellApproxCmonoLinked.paProof,
      `PellApproxCmonoLinked.target,
      `Peanlib.PellApproxCmonoFormal.fullDerivation,
      `PellApproxItotalLinked.paProof,
      `PellApproxItotalLinked.target,
      `PellApproxIbaseLinked.paProof,
      `PellApproxIbaseLinked.target,
      `PellApproxIcubeLinked.paProof,
      `PellApproxIcubeLinked.target,
      `PellApproxInextLinked.paProof,
      `PellApproxInextLinked.target,
      `PellApproxErootLinked.paProof,
      `PellApproxErootLinked.target,
      `PellApproxEnearLinked.paProof,
      `PellApproxEnearLinked.target,
      `PellApproxExLinked.paProof,
      `PellApproxExLinked.target,
      `PellApproxEforwardLinked.paProof,
      `PellApproxEforwardLinked.target,
      `PellApproxEreverseLinked.paProof,
      `PellApproxEreverseLinked.target,
      `PellApproxEuniformLinked.paProof,
      `PellApproxEuniformLinked.target,
      `PellApproxEerrLinked.paProof,
      `PellApproxEerrLinked.target,
      `PellApproxEerrstrictLinked.paProof,
      `PellApproxEerrstrictLinked.target,
      `PellApproxEsmallLinked.paProof,
      `PellApproxEsmallLinked.target,
      `Peanlib.PellApproxEsmallFormal.fullDerivation,
      `PellApproxEratioLinked.paProof,
      `PellApproxEratioLinked.target,
      `Peanlib.PellApproxEratioFormal.fullDerivation,
      `PellApproxDbucketLinked.paProof,
      `PellApproxDbucketLinked.target,
      `PellApproxDtableLinked.paProof,
      `PellApproxDtableLinked.target,
      `PellApproxDbucketDupLinked.paProof,
      `PellApproxDbucketDupLinked.target,
      `Peanlib.PellApproxDbucketDupFormal.fullDerivation,
      `PellApproxDapproxLinked.paProof,
      `PellApproxDapproxLinked.target,
      `Peanlib.PellApproxDapproxFormal.fullDerivation,
      `PellApproxRcancelLinked.paProof,
      `PellApproxRcancelLinked.target,
      `PellApproxRdescentLinked.paProof,
      `PellApproxRdescentLinked.target,
      `Peanlib.PellApproxRdescentFormal.fullDerivation,
      `PellApproxRinductLinked.paProof,
      `PellApproxRinductLinked.target,
      `Peanlib.PellApproxRinductFormal.fullDerivation,
      `PellApproxRratioLinked.paProof,
      `PellApproxRratioLinked.target,
      `Peanlib.PellApproxRratioFormal.fullDerivation,
      `PellApproxEunboundedLinked.paProof,
      `PellApproxEunboundedLinked.target,
      `Peanlib.PellApproxEunboundedFormal.fullDerivation,
      `PellApproxLnormLinked.paProof,
      `PellApproxLnormLinked.target,
      `PellApproxCrecordLinked.paProof,
      `PellApproxCrecordLinked.target,
      `Peanlib.PellApproxCrecordFormal.fullDerivation,
      `PellApproxLdigitLinked.paProof,
      `PellApproxLdigitLinked.target,
      `PellApproxLboundLinked.paProof,
      `PellApproxLboundLinked.target,
      `Peanlib.PellApproxLboundFormal.fullDerivation,
      `PellApproxClabelLinked.paProof,
      `PellApproxClabelLinked.target,
      `Peanlib.PellApproxClabelFormal.fullDerivation,
      `PellApproxCtableLinked.paProof,
      `PellApproxCtableLinked.target,
      `PellApproxCcollisionLinked.paProof,
      `PellApproxCcollisionLinked.target,
      `Peanlib.PellApproxCcollisionFormal.fullDerivation,
      `PellApproxLdigitinjLinked.paProof,
      `PellApproxLdigitinjLinked.target,
      `PellApproxLinjLinked.paProof,
      `PellApproxLinjLinked.target,
      `Peanlib.PellApproxLinjFormal.fullDerivation,
      `PellApproxCsameLinked.paProof,
      `PellApproxCsameLinked.target,
      `Peanlib.PellApproxCsameFormal.fullDerivation,
      `PellApproxQresLinked.paProof,
      `PellApproxQresLinked.target,
      `PellApproxQzeroLinked.paProof,
      `PellApproxQzeroLinked.target,
      `PellApproxQmodLinked.paProof,
      `PellApproxQmodLinked.target,
      `Peanlib.PellApproxQmodFormal.fullDerivation,
      `PellApproxQnormmodLinked.paProof,
      `PellApproxQnormmodLinked.target,
      `Peanlib.PellApproxQnormmodFormal.fullDerivation,
      `PellApproxQcrossLinked.paProof,
      `PellApproxQcrossLinked.target,
      `Peanlib.PellApproxQcrossFormal.fullDerivation,
      `PellApproxQrawLinked.paProof,
      `PellApproxQrawLinked.target,
      `PellApproxQcrosszeroLinked.paProof,
      `PellApproxQcrosszeroLinked.target,
      `PellApproxQcancelLinked.paProof,
      `PellApproxQcancelLinked.target,
      `Peanlib.PellApproxQcancelFormal.fullDerivation,
      `PellApproxQnonzeroLinked.paProof,
      `PellApproxQnonzeroLinked.target,
      `Peanlib.PellApproxQnonzeroFormal.fullDerivation,
      `PellApproxQrawboundsLinked.paProof,
      `PellApproxQrawboundsLinked.target,
      `PellApproxQquotientLinked.paProof,
      `PellApproxQquotientLinked.target,
      `PellApproxQdividedLinked.paProof,
      `PellApproxQdividedLinked.target,
      `PellApproxQboundLinked.paProof,
      `PellApproxQboundLinked.target,
      `Peanlib.PellApproxQboundFormal.fullDerivation,
      `PellApproxQnzLinked.paProof,
      `PellApproxQnzLinked.target,
      `PellApproxQsquareLinked.paProof,
      `PellApproxQsquareLinked.target,
      `PellApproxQmagnormLinked.paProof,
      `PellApproxQmagnormLinked.target,
      `Peanlib.PellApproxQmagnormFormal.fullDerivation,
      `PellApproxQsolutionLinked.paProof,
      `PellApproxQsolutionLinked.target,
      `Peanlib.PellApproxQsolutionFormal.fullDerivation,
      `PellApproxFinalLinked.paProof,
      `PellApproxFinalLinked.target,
      `Peanlib.PellApproxFinalFormal.fullDerivation,
      `PellApproxMxLinked.paProof,
      `PellApproxMxLinked.target,
      `PellApproxMyLinked.paProof,
      `PellApproxMyLinked.target,
      `PellApproxMleastLinked.paProof,
      `PellApproxMleastLinked.target,
      `PellApproxMfinalLinked.paProof,
      `PellApproxMfinalLinked.target,
      `Peanlib.PellApproxMfinalFormal.fullDerivation,
      `PellApproxMunitLinked.paProof,
      `PellApproxMunitLinked.target,
      `PellApproxMdecodeLinked.paProof,
      `PellApproxMdecodeLinked.target,
      `Peanlib.PellApproxMdecodeFormal.fullDerivation,
      `PellApproxMnonzeroLinked.paProof,
      `PellApproxMnonzeroLinked.target,
      `PellMinimumTerminalLinked.paProof,
      `PellMinimumTerminalLinked.target,
      `Peanlib.PellMinimumFormal.fullDerivation,
      `Peanlib.PellMinimumFormal.exportedNegative]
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
    logInfo m!"PELLRAW {source} {rawDeps}; actual fresh source absent transitively; full PA reached; visited {visited.size}; components 64"
#print axioms Peanlib.PellMinimumExact.exactFund
#print axioms Peanlib.PellMinimumExact.exactPos
#print axioms Peanlib.PellMinimumExact.exactNontrivial
