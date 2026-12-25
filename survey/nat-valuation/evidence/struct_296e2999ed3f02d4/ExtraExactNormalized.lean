import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : ((1:Nat) < _x0)) (_x2 : Nat), (((Peanlib.ValuationView.padicValNat _x0 (Nat.pow _x0 _x2)), (Peanlib.ValuationView.divMaxPow (Nat.pow _x0 _x2) _x0)) = (_x2, (1:Nat))) := by
  intro x0 x1 x2
  have certificate := Peanlib.Structural.original x0 x2 ( x1 )
  exact (Prod.ext ( certificate ).1 ( certificate ).2)
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
