import Raw
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.modEq_list_prod_iff
  let proof := `Peanlib.CRTListExact.raw_modEqListProd
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.CRTListExact.modEqListProd | throwError "view missing"
  unless view.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Peanlib.CRTListExact.modEqListProd do throwError "PA view missing"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "unexpected source type axiom dependencies"
  addDecl (.thmDecl {name := `Peanlib.CRTListExact.checked_modEqListProd, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps2 ← collectAxioms `Peanlib.CRTListExact.checked_modEqListProd
  unless deps2.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.CRTListExact.raw_modEqListProd
#print axioms Peanlib.CRTListExact.checked_modEqListProd
