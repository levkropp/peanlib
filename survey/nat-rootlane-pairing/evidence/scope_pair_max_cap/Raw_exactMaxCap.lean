import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pair_lt_max_add_one_sq | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactMaxCap, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactMaxCap})
#print axioms Peanlib.PairExact.raw_exactMaxCap
