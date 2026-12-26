import Exact
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.modEq_list_prod_iff | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.CRTListExact.raw_modEqListProd, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.CRTListExact.modEqListProd})
#print axioms Peanlib.CRTListExact.raw_modEqListProd
