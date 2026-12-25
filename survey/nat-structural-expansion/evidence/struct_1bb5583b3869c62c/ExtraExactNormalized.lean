import GraphBridge
import Mathlib.Data.Nat.Choose.Bounds
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a0 = 0)) → ((2 ≤ a1) → ((chooseNat a0 a1) < (Nat.pow a0 a1)))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
