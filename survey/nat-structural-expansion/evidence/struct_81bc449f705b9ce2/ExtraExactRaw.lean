import GraphBridge
import Mathlib.Data.Nat.Basic
theorem Peanlib.StructuralExtra.view : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (0:Nat)))) {_x2 : Nat} {_x3 : Nat} (_x4 : ((_x2 ^ _x0) = (_x3 ^ _x0))), (_x2 = _x3) := by
  intro x0 x1 x2 x3 x4
  have certificate := Peanlib.Structural.original x0 x2 x3 (fun h0 => ( x1 ) ( h0 )) ( x4 )
  exact ( certificate )
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.pow_left_injective | throwError "raw missing"
  addDecl (.thmDecl {name := `Peanlib.StructuralExtra.exact, levelParams := raw.levelParams, type := raw.type, value := mkConst `Peanlib.StructuralExtra.view})
#print axioms Peanlib.StructuralExtra.view
#print axioms Peanlib.StructuralExtra.exact
