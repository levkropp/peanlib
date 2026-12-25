import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ (_x0 : Nat), (((Peanlib.ValuationView.padicValNat _x0 (1:Nat)), (Peanlib.ValuationView.divMaxPow (1:Nat) _x0)) = ((0:Nat), (1:Nat))) := by
  intro x0
  have certificate := Peanlib.Structural.original x0
  exact (Prod.ext ( certificate ).1 ( certificate ).2)
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
