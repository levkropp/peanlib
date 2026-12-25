import GraphBridge
import Mathlib.Data.Nat.Choose.Central
open Peanlib.Compare
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.centralBinom_strictMono | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.StructuralExtra.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.Structural.original})
#print axioms Peanlib.StructuralExtra.exact
