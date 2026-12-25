import GraphBridge
import Mathlib.Data.Nat.Log
open Peanlib.Compare
theorem Peanlib.StructuralExtra.view : ∀ {_x0 : Nat} {_x1 : Nat} (_x2 : ((Nat.succ (1:Nat)) ≤ _x1)) {_x3 : Nat} (_x4 : ((Nat.succ (1:Nat)) ≤ _x3)) (_x5 : (_x1 ≤ _x3)), ((Peanlib.Compare.floorLog _x3 _x0) ≤ (Peanlib.Compare.floorLog _x1 _x0)) := by
  intro x0 x1 x2 x3 x4 x5
  have certificate := Peanlib.Structural.original x0 x1 x3 ( x2 ) ( x4 ) ( x5 )
  exact ( certificate )
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.log_antitone_left | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.StructuralExtra.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.StructuralExtra.view})
#print axioms Peanlib.StructuralExtra.view
#print axioms Peanlib.StructuralExtra.exact
