import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.unpair_lt | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactUnpairLt, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactUnpairLt})
#print axioms Peanlib.PairExact.raw_exactUnpairLt
