import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.sub_eq_psub | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactSubGetD, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactSubGetD})
#print axioms Peanlib.PartialSubExact.raw_exactSubGetD
