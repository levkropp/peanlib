import GraphBridge
import Mathlib.Data.Nat.Prime.Pow
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a1 = 0)) → ((Peanlib.ScopeListSum.cleanMinFac (Nat.pow a0 a1)) = (Peanlib.ScopeListSum.cleanMinFac a0))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
