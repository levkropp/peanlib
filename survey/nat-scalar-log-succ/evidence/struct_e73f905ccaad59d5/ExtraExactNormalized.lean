import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((¬ (a0 = 0)) → (((floorLog 2 a0) = (Peanlib.ValuationView.padicValNat 2 (a0 + 1))) → False))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
