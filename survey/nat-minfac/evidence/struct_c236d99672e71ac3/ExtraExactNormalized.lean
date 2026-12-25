import GraphBridge
import Mathlib.Data.Nat.Prime.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((0 < a0) → ((Peanlib.ScopeListSum.cleanMinFac a0) ≤ a0))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
