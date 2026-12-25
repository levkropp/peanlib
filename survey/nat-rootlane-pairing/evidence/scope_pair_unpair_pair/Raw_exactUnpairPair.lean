import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.unpair_pair | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactUnpairPair, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactUnpairPair})
#print axioms Peanlib.PairExact.raw_exactUnpairPair
