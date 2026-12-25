import GraphBridge
import Mathlib.Data.Nat.Choose.Central
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((centralNat a0) ≤ (Nat.pow 4 a0))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
