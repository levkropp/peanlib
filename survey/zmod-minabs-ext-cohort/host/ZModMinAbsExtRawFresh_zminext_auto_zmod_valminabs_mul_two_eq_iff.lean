import ZModMinAbsExtPort_f6039f2ff7e9e3b0
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.valMinAbs_mul_two_eq_iff
  let proof := `Peanlib.ZModInt.zminext_auto_zmod_valminabs_mul_two_eq_iff
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.ZModInt.checked_zminext_auto_zmod_valminabs_mul_two_eq_iff
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
