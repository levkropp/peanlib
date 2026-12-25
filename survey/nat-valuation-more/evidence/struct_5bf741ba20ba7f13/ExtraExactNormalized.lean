import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} {_x1 : Nat} {_x2 : Nat} {_x3 : Nat} (_x4 : (¬ (_x1 = (0:Nat)))) (_x5 : (((Nat.pow _x0 _x2) * _x3) = _x1)) (_x6 : (¬ (_x0 ∣ _x3))), (((Peanlib.ValuationView.padicValNat _x0 _x1), (Peanlib.ValuationView.divMaxPow _x1 _x0)) = (_x2, _x3)) := by
  intro x0 x1 x2 x3 x4 x5 x6
  have certificate := Peanlib.Structural.original x0 x1 x2 x3 (fun h0 => ( x4 ) ( h0 )) ( x5 ) (fun h0 => ( x6 ) ( h0 ))
  exact (Prod.ext ( certificate ).1 ( certificate ).2)
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
