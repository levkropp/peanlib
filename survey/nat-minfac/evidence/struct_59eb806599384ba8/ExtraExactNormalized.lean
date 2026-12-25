import GraphBridge
import Mathlib.Data.Nat.Prime.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (((Peanlib.ScopeListSum.cleanMinFac a0) = 2) ↔ (2 ∣ a0))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
