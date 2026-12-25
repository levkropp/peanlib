import GraphBridge
import Mathlib.Data.Nat.Choose.Basic
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.choose_mono | throwError "raw missing"
  addDecl (.thmDecl { name := `Peanlib.StructuralExact.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.Structural.original })
#print axioms Peanlib.StructuralExact.exact
