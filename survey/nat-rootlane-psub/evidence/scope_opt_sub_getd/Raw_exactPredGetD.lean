import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pred_eq_ppred | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactPredGetD, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactPredGetD})
#print axioms Peanlib.PartialSubExact.raw_exactPredGetD
