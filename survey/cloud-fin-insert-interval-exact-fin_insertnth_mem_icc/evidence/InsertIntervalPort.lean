import Replay
import FinTupleOrder
import Mathlib.Order.Fin.Tuple
namespace Peanlib.CloudFinInsertInterval
open Peanlib.FinTupleInsert Peanlib.FinTupleOrder
universe u

theorem insertMemIcc : ∀ {n : Nat} {α : Fin (n+1) → Type u}
    [inst : ∀ i, Preorder (α i)] {i : Fin (n+1)} {x : α i}
    {p : ∀ j, α (i.succAbove j)} {q1 q2 : ∀ j, α j},
    ((∀ j, q1 j ≤ insertCF i x p j) ∧ (∀ j, insertCF i x p j ≤ q2 j)) ↔
    (q1 i ≤ x ∧ x ≤ q2 i) ∧
      (∀ j, q1 (i.succAbove j) ≤ p j) ∧ (∀ j, p j ≤ q2 (i.succAbove j)) := by
  intro n α inst i x p q1 q2
  let c := Replay.exportedNegative
  constructor
  · intro h
    have lo := (leInsert c i x p q1).mp h.1
    have hi := (insertLe c i x p q2).mp h.2
    exact ⟨⟨lo.1,hi.1⟩,lo.2,hi.2⟩
  · intro h
    exact ⟨(leInsert c i x p q1).mpr ⟨h.1.1,h.2.1⟩,
      (insertLe c i x p q2).mpr ⟨h.1.2,h.2.2⟩⟩
end Peanlib.CloudFinInsertInterval
#print axioms Peanlib.CloudFinInsertInterval.insertMemIcc
