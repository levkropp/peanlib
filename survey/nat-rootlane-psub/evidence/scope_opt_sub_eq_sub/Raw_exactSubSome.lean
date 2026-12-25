import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.psub_eq_sub | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactSubSome, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactSubSome})
#print axioms Peanlib.PartialSubExact.raw_exactSubSome
