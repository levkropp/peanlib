import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.fib_add_two_strictMono | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.GreatestFibExact.raw_exactShiftStrict, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.GreatestFibExact.exactShiftStrict})
#print axioms Peanlib.GreatestFibExact.raw_exactShiftStrict
