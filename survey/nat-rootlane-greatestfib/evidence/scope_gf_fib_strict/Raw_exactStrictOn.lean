import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.fib_strictMonoOn | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.GreatestFibExact.raw_exactStrictOn, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.GreatestFibExact.exactStrictOn})
#print axioms Peanlib.GreatestFibExact.raw_exactStrictOn
