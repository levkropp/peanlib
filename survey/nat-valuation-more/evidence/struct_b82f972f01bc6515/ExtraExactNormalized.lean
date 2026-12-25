import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (1:Nat)))) {_x2 : Nat} {_x3 : Nat} (_x4 : (¬ (_x2 = (0:Nat)))), (((Nat.pow _x0 _x3) ∣ _x2) ↔ (_x3 ≤ (Peanlib.ValuationView.padicValNat _x0 _x2))) := by
  intro x0 x1 x2 x3 x4
  have certificate := Peanlib.Structural.original x0 x2 x3 (fun h0 => ( x1 ) ( h0 )) (fun h0 => ( x4 ) ( h0 ))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
