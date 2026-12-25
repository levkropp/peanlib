import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Fin.coe_castPred,`Peanlib.FinLogical.exact_0,`Peanlib.FinLogical.checked_0),(`Fin.castSucc_castPred,`Peanlib.FinLogical.exact_1,`Peanlib.FinLogical.checked_1)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinLogical.checked_0
#print axioms Peanlib.FinLogical.checked_1
