import GroupedPort_933e1a0202197bed
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.count_diff
  let proof := `Peanlib.FinFunctionExact.exact_26fcf319724e
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_26fcf319724e, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_26fcf319724e
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_26fcf319724e
#print axioms Peanlib.FinFunctionExact.checked_26fcf319724e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.countP_diff
  let proof := `Peanlib.FinFunctionExact.exact_ba97ab962fe5
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_ba97ab962fe5, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_ba97ab962fe5
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_ba97ab962fe5
#print axioms Peanlib.FinFunctionExact.checked_ba97ab962fe5
