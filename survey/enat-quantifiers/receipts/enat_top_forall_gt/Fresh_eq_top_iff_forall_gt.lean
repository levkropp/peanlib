import Exact_eq_top_iff_forall_gt
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ENat.eq_top_iff_forall_gt
  let proof := `Peanlib.ENatQuantifierExact.eq_top_iff_forall_gt
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
  for c in raw.type.getUsedConstants do
    unless (← collectAxioms c).isEmpty do throwError "Unexpected raw type dependency"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  addDecl (.thmDecl {name := `Peanlib.ENatQuantifierExact.checked_eq_top_iff_forall_gt, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
#print axioms Peanlib.ENatQuantifierExact.checked_eq_top_iff_forall_gt
#print axioms Peanlib.ENatQuantifierExact.eq_top_iff_forall_gt
