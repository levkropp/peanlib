import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (0:Nat)))) (_x2 : Nat) (_x3 : Nat), ((Peanlib.ValuationView.divMaxPow ((Nat.pow _x0 _x3) * _x2) _x0) = (Peanlib.ValuationView.divMaxPow _x2 _x0)) := by
  intro x0 x1 x2 x3
  have certificate := Peanlib.Structural.original x0 x2 x3 (fun h0 => ( x1 ) ( h0 ))
  exact ( certificate )
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
