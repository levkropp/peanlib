import ENatConcretePort_d30e173b4cdd
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ENat.add_lt_add_of_lt_of_le
  let proof := `Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add_of_lt_of_le
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay_enatc_addstrict_d30e173b4cdd.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.ENatConcrete.checked_enatc_auto_enat_add_lt_add_of_lt_of_le
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
