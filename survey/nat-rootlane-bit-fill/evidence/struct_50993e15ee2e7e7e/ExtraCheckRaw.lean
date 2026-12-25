import ExtraExactRaw
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.shiftLeft'_true_eq_mul_pow
  let proof := `Peanlib.StructuralExtra.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "graph proof missing"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Peanlib.StructuralExtra.view do throwError "normalized PA-derived view missing"
  let some (.thmInfo v) := env.find? `Peanlib.StructuralExtra.view | throwError "view missing"
  if v.value.getUsedConstants.contains source then throwError "source theorem used in view proof"
  unless v.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "graph export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.StructuralExtra.checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let checkedDeps ← collectAxioms `Peanlib.StructuralExtra.checked
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.StructuralExtra.exact
#print axioms Peanlib.StructuralExtra.checked
