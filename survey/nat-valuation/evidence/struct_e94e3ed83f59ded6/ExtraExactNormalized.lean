import GraphBridge
import Mathlib.Data.Nat.MaxPowDiv
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (∀ a1 : Nat, ((Peanlib.ValuationView.padicValNat a0 a1) = (Peanlib.ValuationView.padicValNat a0 a1)))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
