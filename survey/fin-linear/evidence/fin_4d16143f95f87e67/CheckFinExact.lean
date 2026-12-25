import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Nat.stirlingFirst_zero_succ,`Peanlib.FinLinear.exact_1,`Peanlib.FinLinear.checked_1),(`Nat.stirlingFirst_succ_zero,`Peanlib.FinLinear.exact_2,`Peanlib.FinLinear.checked_2),(`Nat.stirlingSecond_zero_succ,`Peanlib.FinLinear.exact_3,`Peanlib.FinLinear.checked_3),(`Nat.stirlingSecond_succ_zero,`Peanlib.FinLinear.exact_4,`Peanlib.FinLinear.checked_4)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinLinear.checked_1
#print axioms Peanlib.FinLinear.checked_2
#print axioms Peanlib.FinLinear.checked_3
#print axioms Peanlib.FinLinear.checked_4
