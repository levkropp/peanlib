import FinFunctionExactRaw_a0980ee8e5e9
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.lt_of_injective_of_notMem
  let proof := `Peanlib.FinFunctionExact.exact_a0980ee8e5e9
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_a0980ee8e5e9, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_a0980ee8e5e9
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_a0980ee8e5e9
#print axioms Peanlib.FinFunctionExact.checked_a0980ee8e5e9
