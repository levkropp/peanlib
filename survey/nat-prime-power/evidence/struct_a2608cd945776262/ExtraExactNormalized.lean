import GraphBridge
import Mathlib.Data.Nat.GCD.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : ((0:Nat) < _x0)) (_x2 : Nat) (_x3 : Nat), ((Nat.Coprime (Nat.pow _x2 _x0) _x3) ↔ (Nat.Coprime _x2 _x3)) := by
  intro x0 x1 x2 x3
  have certificate := Peanlib.Structural.original x0 x2 x3 ( x1 )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
