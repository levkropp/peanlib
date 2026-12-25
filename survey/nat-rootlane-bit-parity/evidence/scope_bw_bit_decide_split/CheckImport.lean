import RawExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.bit_decide_mod_two_eq_one_shiftRight_one
  let proof := `Peanlib.ParityExtra.rawExact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.ParityExtra.exact | throwError "view missing"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "graph missing"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  unless view.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "PA graph missing"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless clean.value.getUsedConstants.contains `Peanlib.ParityExtra.exact do throwError "normalized PA view missing"
  unless rawDeps.isEmpty do throwError "raw type dependencies unexpectedly nonempty"
  addDecl (.thmDecl {name := `Peanlib.ParityExtra.checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps ← collectAxioms `Peanlib.ParityExtra.checked
  unless deps.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.ParityExtra.rawExact
#print axioms Peanlib.ParityExtra.checked
