import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pair_lt_pair_left | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactMonoLeft, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactMonoLeft})
#print axioms Peanlib.PairExact.raw_exactMonoLeft
