import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.psub_succ | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PartialSubExact.raw_exactSucc, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PartialSubExact.exactSucc})
#print axioms Peanlib.PartialSubExact.raw_exactSucc
