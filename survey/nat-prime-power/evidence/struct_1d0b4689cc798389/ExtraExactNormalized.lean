import GraphBridge
import Mathlib.Data.Nat.ModEq
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, (∀ a3 : Nat, ((sameMod a0 a1 a2) → (sameMod a0 (Nat.pow a1 a3) (Nat.pow a2 a3))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
