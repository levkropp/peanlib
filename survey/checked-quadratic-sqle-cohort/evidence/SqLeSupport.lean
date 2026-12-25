import Mathlib.NumberTheory.Zsqrtd.Basic
namespace Peanlib.CheckedQuadSqLe
def qSqLe (a c b d:Nat) : Prop := c*a*a≤d*b*b
def NLe (a b:Nat) : Prop := (∀ k:Nat, a+k=b→False)→False
theorem leToNLe {a b:Nat} (h:a≤b) : NLe a b := by
  intro no
  obtain ⟨k,e⟩ := Nat.le.dest h
  exact no k e
theorem nleToLe {a b:Nat} (h:NLe a b) : a≤b :=
  Decidable.byContradiction (fun no=>h (fun k e=>no (Nat.le.intro e)))
end Peanlib.CheckedQuadSqLe
#print axioms Peanlib.CheckedQuadSqLe.leToNLe
#print axioms Peanlib.CheckedQuadSqLe.nleToLe
