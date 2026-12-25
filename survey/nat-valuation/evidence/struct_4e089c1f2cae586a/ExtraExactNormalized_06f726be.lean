import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((Peanlib.ValuationView.padicValNat a0 0) = 0)) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
