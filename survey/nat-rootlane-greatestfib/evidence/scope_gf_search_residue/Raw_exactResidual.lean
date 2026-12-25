import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.greatestFib_sub_fib_greatestFib_le_greatestFib | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.GreatestFibExact.raw_exactResidual, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.GreatestFibExact.exactResidual})
#print axioms Peanlib.GreatestFibExact.raw_exactResidual
