import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((((a0 * a2) < a1) ∧ (a1 < (a0 * (a2 + 1)))) → ((Peanlib.ValuationView.padicValNat a0 a1) = 0))))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
