import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((¬ (a0 = 0)) → ((Peanlib.ValuationView.divMaxPow a0 a0) = 1))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
