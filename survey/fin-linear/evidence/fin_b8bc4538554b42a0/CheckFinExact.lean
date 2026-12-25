import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Fin.cast_eq_self,`Peanlib.FinLinear.exact_0,`Peanlib.FinLinear.checked_0),(`Fin.castAddEmb_apply,`Peanlib.FinLinear.exact_1,`Peanlib.FinLinear.checked_1),(`Fin.castSuccEmb_apply,`Peanlib.FinLinear.exact_2,`Peanlib.FinLinear.checked_2),(`Fin.castSucc_castAdd,`Peanlib.FinLinear.exact_3,`Peanlib.FinLinear.checked_3)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinLinear.checked_0
#print axioms Peanlib.FinLinear.checked_1
#print axioms Peanlib.FinLinear.checked_2
#print axioms Peanlib.FinLinear.checked_3
