import GraphBridge
import Mathlib.Data.Nat.Prime.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a1 = 0)) → ((a1 < (Peanlib.ScopeListSum.cleanMinFac a0)) → ((Nat.gcd a0 a1) = 1))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
