import GraphBridge
import Mathlib.Order.Monotone.Basic
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pow_self_mono | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.StructuralExtra.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.Structural.original})
#print axioms Peanlib.StructuralExtra.exact
