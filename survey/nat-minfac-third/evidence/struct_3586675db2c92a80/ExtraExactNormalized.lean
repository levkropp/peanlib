import GraphBridge
import Mathlib.Data.Nat.Prime.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (((a1 = 1) ∨ (a0 ≤ (Peanlib.ScopeListSum.cleanMinFac a1))) ↔ (∀ a2 : Nat, ((2 ≤ a2) → ((a2 ∣ a1) → (a0 ≤ a2))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
