import GraphBridge
import Mathlib.Data.Nat.Prime.Factorial
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a0 = 1)) → ((Nat.Coprime a0 (facNat a1)) ↔ (a1 < (Peanlib.ScopeListSum.cleanMinFac a0)))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
