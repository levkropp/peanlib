import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pair_eq_of_unpair_eq | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.PairExact.raw_exactPairEqOfUnpair, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.PairExact.exactPairEqOfUnpair})
#print axioms Peanlib.PairExact.raw_exactPairEqOfUnpair
