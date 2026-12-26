import FinFunctionExactRaw_23afd9cdb7f6
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.mem_dropLast_iff_idxOf_lt
  let proof := `Peanlib.FinFunctionExact.exact_23afd9cdb7f6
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
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected raw type conversion"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_23afd9cdb7f6, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_23afd9cdb7f6
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_23afd9cdb7f6
#print axioms Peanlib.FinFunctionExact.checked_23afd9cdb7f6
