import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : ((1:Nat) < _x0)) (_x2 : Nat), ((Peanlib.ValuationView.padicValNat _x0 (Nat.pow _x0 _x2)) = _x2) := by
  intro x0 x1 x2
  have certificate := Peanlib.Structural.original x0 x2 ( x1 )
  exact ( certificate )
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
