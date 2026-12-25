import DivPolyPort_014a77a2466d409c
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Int.mul_dvd_of_dvd_div, `Peanlib.SignedDiv.divpoly_auto_int_mul_dvd_of_dvd_div, `Peanlib.SignedDiv.checked_divpoly_auto_int_mul_dvd_of_dvd_div)]
  for (source, proof, checked) in pairs do
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay_divpoly_auto_014a77a2466d409c.exportedNegative do throwError "unconditional PA replay export missing"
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
