import ParityPort_1d921390e94fc229
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Int.two_not_dvd_two_mul_add_one, `Peanlib.SignedDiv.parity_auto_int_two_not_dvd_two_mul_add_one, `Peanlib.SignedDiv.checked_parity_auto_int_two_not_dvd_two_mul_add_one)]
  for (source, proof, checked) in pairs do
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay_parity_auto_1d921390e94fc229.exportedNegative do throwError "unconditional PA replay export missing"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    unless rawDeps.isEmpty do throwError "raw source type axiom dependencies: {rawDeps}"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
    addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
    unless (← collectAxioms checked).isEmpty do throwError "raw source declaration depends on axioms"
    logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
