import GraphBridge
import Mathlib.Algebra.Order.Group.Nat
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : _x0 ≠ 0) {_x2 _x3 : Nat} (_x4 : _x2 < _x3), Nat.pow _x2 _x0 < Nat.pow _x3 _x0 := by
  intro x0 x1 x2 x3 x4
  have certificate := Peanlib.Structural.original x0 x2 x3 (fun h0 => ( x1 ) ( h0 )) ( x4 )
  exact ( certificate )
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
