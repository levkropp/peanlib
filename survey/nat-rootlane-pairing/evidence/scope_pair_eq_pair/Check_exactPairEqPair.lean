import Raw_exactPairEqPair
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.pair_eq_pair
  let proof := `Peanlib.PairExact.raw_exactPairEqPair
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.PairExact.exactPairEqPair | throwError "view missing"
  let some (.thmInfo checkedGraph) := env.find? `Peanlib.PairExact.exactPairEqPair | throwError "PA graph missing"
  unless checkedGraph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  unless view.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA view export missing"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless clean.value.getUsedConstants.contains `Peanlib.PairExact.exactPairEqPair do throwError "PA view absent from raw theorem"
  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"
  addDecl (.thmDecl {name := `Peanlib.PairExact.checked_exactPairEqPair, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps2 ← collectAxioms `Peanlib.PairExact.checked_exactPairEqPair
  unless deps2.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.PairExact.raw_exactPairEqPair
#print axioms Peanlib.PairExact.checked_exactPairEqPair
