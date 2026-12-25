import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.isStrongDvdSequence_fib | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.FastFibExact.raw_exactStrong, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.FastFibExact.exactStrong})
#print axioms Peanlib.FastFibExact.raw_exactStrong
