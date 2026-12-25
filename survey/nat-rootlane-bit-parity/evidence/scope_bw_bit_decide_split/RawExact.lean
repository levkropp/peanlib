import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.bit_decide_mod_two_eq_one_shiftRight_one | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.ParityExtra.rawExact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.ParityExtra.exact})
#print axioms Peanlib.ParityExtra.rawExact
