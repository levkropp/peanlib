import Arithmetic
import Mathlib.Order.Compare
namespace Peanlib.CompareObservationExact
private abbrev A := Replay.arithmetic
private def code : Ordering → Nat | .lt => 0 | .eq => 1 | .gt => 2
private def leftBit : Ordering → Nat | .lt => 1 | .eq => 0 | .gt => 0
private def rightBit : Ordering → Nat | .lt => 0 | .eq => 0 | .gt => 1
private theorem codeInj {x y : Ordering} (h : code x=code y) : x=y := by cases x <;> cases y <;> first | rfl | contradiction
private theorem leftBound (o : Ordering) : leftBit o=0 ∨ leftBit o=1 := by cases o <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem rightBound (o : Ordering) : rightBit o=0 ∨ rightBit o=1 := by cases o <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem obsGraph (o : Ordering) : code o+leftBit o=1+rightBit o := by cases o <;> rfl
private theorem leftTruth {α : Type u} [Preorder α] {a b : α} {o : Ordering} (h : o.Compares a b) : leftBit o=1 ↔ a<b := by
  cases o with
  | lt => exact ⟨fun _ => h, fun _ => rfl⟩
  | eq => exact ⟨fun z => Nat.noConfusion z, fun k => False.elim (ne_of_lt k h)⟩
  | gt => exact ⟨fun z => Nat.noConfusion z, fun k => False.elim (lt_asymm h k)⟩
private theorem rightTruth {α : Type u} [Preorder α] {a b : α} {o : Ordering} (h : o.Compares a b) : rightBit o=1 ↔ b<a := by
  cases o with
  | lt => exact ⟨fun z => Nat.noConfusion z, fun k => False.elim (lt_asymm h k)⟩
  | eq => exact ⟨fun z => Nat.noConfusion z, fun k => False.elim (ne_of_lt k h.symm)⟩
  | gt => exact ⟨fun _ => h, fun _ => rfl⟩
private theorem sameBit {P : Prop} {p q : Nat} (hp : p=0∨p=1) (hq : q=0∨q=1)
    (h : p=1 ↔ P) (k : q=1 ↔ P) : p=q := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact hp.trans hq.symm
  · exact False.elim (Nat.noConfusion (hp.symm.trans (h.mpr (k.mp hq))))
  · exact False.elim (Nat.noConfusion (hq.symm.trans (k.mpr (h.mp hp))))
  · exact hp.trans hq.symm

theorem obsInjCF {α : Type u} [Preorder α] {o₁ : Ordering} {o₂ : Ordering} {a b : α} (h : o₁.Compares a b) (k : o₂.Compares a b) : o₁=o₂ := by
  have e := sameBit (leftBound o₁) (leftBound o₂) (leftTruth h) (leftTruth k)
  have f := sameBit (rightBound o₁) (rightBound o₂) (rightTruth h) (rightTruth k)
  have g := obsGraph o₂
  rw [←e,←f] at g
  exact codeInj (A.2.2.2.1 _ _ _ _ (obsGraph o₁) g)

theorem obsEqLtCF {α : Type u} [Preorder α] {o : Ordering} {a b : α} (h : o.Compares a b) : o=.lt ↔ a<b :=
  ⟨fun e => by rw [e] at h; exact h, fun k => obsInjCF h (show Ordering.Compares .lt a b from k)⟩
theorem obsEqEqCF {α : Type u} [Preorder α] {o : Ordering} {a b : α} (h : o.Compares a b) : o=.eq ↔ a=b :=
  ⟨fun e => by rw [e] at h; exact h, fun k => obsInjCF h (show Ordering.Compares .eq a b from k)⟩
theorem obsEqGtCF {α : Type u} [Preorder α] {o : Ordering} {a b : α} (h : o.Compares a b) : o=.gt ↔ b<a :=
  ⟨fun e => by rw [e] at h; exact h, fun k => obsInjCF h (show Ordering.Compares .gt a b from k)⟩

theorem obsNeLtCF {α : Type u} [Preorder α] {o : Ordering} {a b : α} (h : o.Compares a b) : o≠.lt ↔ b≤a := by
  constructor
  · intro k; cases o with
    | lt => exact False.elim (k rfl)
    | eq => exact le_of_eq h.symm
    | gt => exact le_of_lt h
  · intro k e; exact (not_le_of_gt ((obsEqLtCF h).mp e)) k

theorem obsNeGtCF {α : Type u} [Preorder α] {o : Ordering} {a b : α} (h : o.Compares a b) : o≠.gt ↔ a≤b := by
  constructor
  · intro k; cases o with
    | lt => exact le_of_lt h
    | eq => exact le_of_eq h
    | gt => exact False.elim (k rfl)
  · intro k e; exact (not_le_of_gt ((obsEqGtCF h).mp e)) k
end Peanlib.CompareObservationExact
#print axioms Peanlib.CompareObservationExact.obsInjCF
#print axioms Peanlib.CompareObservationExact.obsEqLtCF
#print axioms Peanlib.CompareObservationExact.obsEqEqCF
#print axioms Peanlib.CompareObservationExact.obsEqGtCF
#print axioms Peanlib.CompareObservationExact.obsNeLtCF
#print axioms Peanlib.CompareObservationExact.obsNeGtCF
