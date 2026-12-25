import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} {_x1 : Nat} (_x2 : (¬ (_x0 ∣ _x1))), (((Peanlib.ValuationView.padicValNat _x0 _x1), (Peanlib.ValuationView.divMaxPow _x1 _x0)) = ((0:Nat), _x1)) := by
  intro x0 x1 x2
  have certificate := Peanlib.Structural.original x0 x1 (fun h0 => ( x2 ) ( h0 ))
  exact (Prod.ext ( certificate ).1 ( certificate ).2)
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
