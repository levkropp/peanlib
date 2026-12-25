import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`PNat.natPred_eq_pred,`Peanlib.FinSubgraph.exact_0,`Peanlib.FinSubgraph.checked_0)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinSubgraph.checked_0
