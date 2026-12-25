import FinFunctionExactRaw_585b1d249ced
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.find_mono_of_le
  let proof := `Peanlib.FinFunctionExact.exact_585b1d249ced
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_585b1d249ced, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_585b1d249ced
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_585b1d249ced
#print axioms Peanlib.FinFunctionExact.checked_585b1d249ced
