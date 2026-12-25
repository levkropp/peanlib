import GraphBridge
import Mathlib.Data.Nat.Prime.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((¬ (a0 = 1)) → ((2 ≤ (Peanlib.ScopeListSum.cleanMinFac a0)) ∧ (((Peanlib.ScopeListSum.cleanMinFac a0) ∣ a0) ∧ (∀ a1 : Nat, ((2 ≤ a1) → ((a1 ∣ a0) → ((Peanlib.ScopeListSum.cleanMinFac a0) ≤ a1)))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
