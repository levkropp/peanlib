import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.add_mod_add_ite | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.CRTArit.raw_addModCarry, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.CRTArit.addModCarry})
#print axioms Peanlib.CRTArit.raw_addModCarry
