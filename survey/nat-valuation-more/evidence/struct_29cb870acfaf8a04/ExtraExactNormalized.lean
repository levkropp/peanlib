import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((¬ (a0 = 1)) → ((¬ (a2 = 0)) → (((Nat.pow a0 a1) ∣ a2) ↔ (a1 ≤ (Peanlib.ValuationView.padicValNat a0 a2)))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
