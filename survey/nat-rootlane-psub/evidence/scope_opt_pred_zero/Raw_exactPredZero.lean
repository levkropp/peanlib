import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.ppred_zero | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactPredZero, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactPredZero})
#print axioms Peanlib.PartialSubExact.raw_exactPredZero
