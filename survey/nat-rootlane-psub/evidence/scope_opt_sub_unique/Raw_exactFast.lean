import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.psub'_eq_psub | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactFast, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactFast})
#print axioms Peanlib.PartialSubExact.raw_exactFast
