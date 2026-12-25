import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.surjective_unpair | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactSurjective, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactSurjective})
#print axioms Peanlib.PairExact.raw_exactSurjective
