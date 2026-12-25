import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.max_sq_add_min_le_pair | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactMinMax, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactMinMax})
#print axioms Peanlib.PairExact.raw_exactMinMax
