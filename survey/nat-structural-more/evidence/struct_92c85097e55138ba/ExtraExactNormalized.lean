import GraphBridge
import Mathlib.NumberTheory.Fermat
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((a0 < a1) → (((Nat.pow 2 (Nat.pow 2 a0)) + 1) < ((Nat.pow 2 (Nat.pow 2 a1)) + 1))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
