import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pair_lt_pair_right | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactMonoRight, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactMonoRight})
#print axioms Peanlib.PairExact.raw_exactMonoRight
