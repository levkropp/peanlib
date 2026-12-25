import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (((Peanlib.ValuationView.padicValNat a0 a1) = 0) ↔ ((a0 = 1) ∨ ((a1 = 0) ∨ (¬ (a0 ∣ a1))))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
