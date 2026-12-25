import GraphBridge
import Mathlib.Data.Nat.Choose.Bounds
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((chooseNat (a0 + a1) a1) ≤ (Nat.pow (a0 + 1) a1)))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
