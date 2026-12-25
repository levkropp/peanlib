import Raw_exactResidual
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.greatestFib_sub_fib_greatestFib_le_greatestFib
  let proof := `Peanlib.GreatestFibExact.raw_exactResidual
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.GreatestFibExact.exactResidual | throwError "view missing"
  let some (.thmInfo checkedGraph) := env.find? `Peanlib.GreatestFibExact.exactResidual | throwError "PA graph missing"
  unless checkedGraph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  unless view.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA view export missing"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless clean.value.getUsedConstants.contains `Peanlib.GreatestFibExact.exactResidual do throwError "PA view absent from raw theorem"
  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"
  addDecl (.thmDecl {name := `Peanlib.GreatestFibExact.checked_exactResidual, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps2 ← collectAxioms `Peanlib.GreatestFibExact.checked_exactResidual
  unless deps2.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.GreatestFibExact.raw_exactResidual
#print axioms Peanlib.GreatestFibExact.checked_exactResidual
