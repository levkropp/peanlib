import GroupedPort
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Num.div_zero
  let proof := `Peanlib.CheckedQuadPort.Num_div_zero
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_Num_div_zero
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Num.mod_zero
  let proof := `Peanlib.CheckedQuadPort.Num_mod_zero
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_Num_mod_zero
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PosNum.pred'_succ'
  let proof := `Peanlib.CheckedQuadPort.PosNum_predprime_succprime
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_PosNum_predprime_succprime
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PosNum.succ'_pred'
  let proof := `Peanlib.CheckedQuadPort.PosNum_succprime_predprime
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_PosNum_succprime_predprime
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
