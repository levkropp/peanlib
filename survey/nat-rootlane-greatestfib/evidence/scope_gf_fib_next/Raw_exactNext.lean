import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.lt_fib_greatestFib_add_one | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.GreatestFibExact.raw_exactNext, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.GreatestFibExact.exactNext})
#print axioms Peanlib.GreatestFibExact.raw_exactNext
