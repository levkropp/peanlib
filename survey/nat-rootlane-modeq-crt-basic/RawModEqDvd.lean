import RootNatModEq
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.modEq_iff_dvd | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.RootNatModEq.raw_modEqDvd, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.RootNatModEq.modEqDvd})
#print axioms Peanlib.RootNatModEq.raw_modEqDvd
