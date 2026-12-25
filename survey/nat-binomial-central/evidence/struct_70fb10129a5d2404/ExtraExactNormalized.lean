import GraphBridge
import Mathlib.Data.Nat.Choose.Sum
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((chooseNat ((2 * a0) + 1) a0) ≤ (Nat.pow 4 a0))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
