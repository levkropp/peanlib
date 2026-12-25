import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.left_le_pair | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactLeftLe, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactLeftLe})
#print axioms Peanlib.PairExact.raw_exactLeftLe
