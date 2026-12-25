import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (1:Nat)))) (_x2 : Nat) (_x3 : Nat), (((Nat.pow _x0 _x2) ∣ _x3) ↔ ((_x3 = (0:Nat)) ∨ (_x2 ≤ (Peanlib.ValuationView.padicValNat _x0 _x3)))) := by
  intro x0 x1 x2 x3
  have certificate := Peanlib.Structural.original x0 x2 x3 (fun h0 => ( x1 ) ( h0 ))
  exact (Iff.intro (fun h0 => (Or.elim ( ( certificate ).mp ( h0 ) ) (fun h1 => Or.inl ( h1 )) (fun p1 => Or.inr ( p1 )))) (fun h0 => ( ( certificate ).mpr (Or.elim ( h0 ) (fun h1 => Or.inl ( h1 )) (fun p1 => Or.inr ( p1 ))) )))
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
