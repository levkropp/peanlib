import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`SimplexCategory.len_mk,`Peanlib.FinGraphs.exact_1,`Peanlib.FinGraphs.checked_1)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    let some (.thmInfo derived) := env.find? exact | throwError "exact theorem missing"
    if derived.value.getUsedConstants.contains src then throwError "source theorem used as proof"
    unless derived.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinGraphs.checked_1
