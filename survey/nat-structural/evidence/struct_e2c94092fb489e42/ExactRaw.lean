import GraphBridge
import Mathlib.Data.Nat.Log
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.clog_monotone | throwError "raw missing"
  addDecl (.thmDecl { name := `Peanlib.StructuralExact.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.Structural.original })
#print axioms Peanlib.StructuralExact.exact
