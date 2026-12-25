import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Fin.le_iff_val_le_val,`Peanlib.FinLogical.exact_0,`Peanlib.FinLogical.checked_0),(`Fin.val_fin_le,`Peanlib.FinLogical.exact_1,`Peanlib.FinLogical.checked_1),(`Fin.castSucc_le_castSucc_iff,`Peanlib.FinLogical.exact_2,`Peanlib.FinLogical.checked_2)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinLogical.checked_0
#print axioms Peanlib.FinLogical.checked_1
#print axioms Peanlib.FinLogical.checked_2
