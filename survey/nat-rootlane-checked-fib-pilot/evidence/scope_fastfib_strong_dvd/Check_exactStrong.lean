import Raw_exactStrong
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.isStrongDvdSequence_fib
  let proof := `Peanlib.FastFibExact.raw_exactStrong
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.FastFibExact.exactStrong | throwError "view missing"
  unless view.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless clean.value.getUsedConstants.contains `Peanlib.FastFibExact.exactStrong do throwError "PA view absent from raw theorem"
  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"
  addDecl (.thmDecl {name := `Peanlib.FastFibExact.checked_exactStrong, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps2 ← collectAxioms `Peanlib.FastFibExact.checked_exactStrong
  unless deps2.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.FastFibExact.raw_exactStrong
#print axioms Peanlib.FastFibExact.checked_exactStrong
