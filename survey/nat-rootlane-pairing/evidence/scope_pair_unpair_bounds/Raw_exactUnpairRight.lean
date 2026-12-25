import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.unpair_right_le | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactUnpairRight, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactUnpairRight})
#print axioms Peanlib.PairExact.raw_exactUnpairRight
