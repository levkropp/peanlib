import IntInitPrimePort_succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  let proof := `Peanlib.IntInitPrimePort.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay_zxgcd_auto_458331cfd9516096.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps == #[`propext] do throwError "unexpected raw source dependency: {rawDeps}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
