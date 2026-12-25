import GraphBridge
import Mathlib.Algebra.Ring.GeomSum
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, (∀ a3 : Nat, ((a0 ∣ a1) → (((Nat.pow a2 a0) - (Nat.pow a3 a0)) ∣ ((Nat.pow a2 a1) - (Nat.pow a3 a1)))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
