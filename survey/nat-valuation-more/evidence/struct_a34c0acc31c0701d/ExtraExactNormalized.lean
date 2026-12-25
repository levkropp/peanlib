import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ (_x0 : Nat), (((Peanlib.ValuationView.padicValNat (0:Nat) _x0), (Peanlib.ValuationView.divMaxPow _x0 (0:Nat))) = ((0:Nat), _x0)) := by
  intro x0
  have certificate := Peanlib.Structural.original x0
  exact (Prod.ext ( certificate ).1 ( certificate ).2)
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
