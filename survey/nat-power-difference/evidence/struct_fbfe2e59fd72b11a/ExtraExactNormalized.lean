import GraphBridge
import Mathlib.Algebra.Ring.GeomSum
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((a0 - a1) ∣ ((Nat.pow a0 a2) - (Nat.pow a1 a2)))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
