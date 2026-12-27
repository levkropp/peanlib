import Replay
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.CloudFinSuccPartition
set_option linter.unusedVariables false
def zeroCF (n : Nat) : Fin (n+1) :=
  ⟨0 % (n+1), Nat.mod_lt 0 (Nat.succ_pos _)⟩
theorem partition {n : Nat} (i : Fin (n+1)) :
    i = zeroCF n ∨ ∃ j : Fin n, i = j.succ := by
  cases h : i.val with
  | zero =>
    apply Or.inl
    apply Fin.eq_of_val_eq
    exact h.trans (Nat.zero_mod _).symm
  | succ j =>
    have hlt : j.succ < n.succ := by
      change j+1 < n+1
      rw [← h]
      exact i.isLt
    have pred : j < n := by
      -- Actual PA order is represented positively here via the normal
      -- natural-number interpretation of the checked negative export.
      apply Decidable.byContradiction
      intro no
      apply Replay.exportedNegative
      intro hpred _
      apply hpred n j
      · intro bad
        obtain ⟨d,e⟩ := Nat.le.dest hlt
        exact bad d e
      · intro d e
        exact no (Nat.le.intro e)
    exact Or.inr ⟨⟨j, pred⟩, Fin.eq_of_val_eq h⟩

theorem forallSucc : ∀ {n : Nat} {P : Fin (n+1) → Prop}, (∀ i,P i) ↔ P (zeroCF n) ∧ ∀ j : Fin n,P j.succ := by
  intro n P
  exact ⟨fun h => ⟨h _,fun _ => h _⟩,fun h i =>
    match partition i with
    | .inl e => e.symm ▸ h.1
    | .inr ⟨j,e⟩ => e.symm ▸ h.2 j⟩

theorem existsSucc : ∀ {n : Nat} {P : Fin (n+1) → Prop}, (∃ i,P i) ↔ P (zeroCF n) ∨ ∃ j : Fin n,P j.succ := by
  intro n P
  constructor
  · rintro ⟨i,hi⟩
    cases partition i with
    | inl e => exact Or.inl (e ▸ hi)
    | inr e =>
      obtain ⟨j,he⟩ := e
      exact Or.inr ⟨j,he ▸ hi⟩
  · intro h
    cases h with
    | inl h => exact ⟨_,h⟩
    | inr h => obtain ⟨j,hj⟩ := h; exact ⟨j.succ,hj⟩
end Peanlib.CloudFinSuccPartition
#print axioms Peanlib.CloudFinSuccPartition.partition
#print axioms Peanlib.CloudFinSuccPartition.forallSucc
#print axioms Peanlib.CloudFinSuccPartition.existsSucc

namespace Peanlib.CloudFinSuccOrder
universe u
open Peanlib.CloudFinSuccPartition
set_option linter.unusedVariables false
theorem predBound {n j : Nat} (hlt : j.succ < n.succ) : j < n := by
  apply Decidable.byContradiction
  intro no
  apply Replay.exportedNegative
  intro hpred _
  apply hpred n j
  · intro bad
    obtain ⟨d,e⟩ := Nat.le.dest hlt
    exact bad d e
  · intro d e
    exact no (Nat.le.intro e)

theorem adjStep {n : Nat} {α : Type u} (r : α → α → Prop) (f : Fin (n+1) → α)
    (h : ∀ i : Fin n, r (f i.castSucc) (f i.succ)) {i j : Fin (n+1)}
    (he : i.val.succ = j.val) : r (f i) (f j) := by
  have hb : i.val.succ < n.succ := he.symm ▸ j.isLt
  let k : Fin n := ⟨i.val, predBound hb⟩
  have e₁ : k.castSucc = i := Fin.eq_of_val_eq rfl
  have e₂ : k.succ = j := Fin.eq_of_val_eq he
  exact e₁ ▸ e₂ ▸ h k

theorem relationGap {n : Nat} {α : Type u} (r : α → α → Prop)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (f : Fin (n+1) → α) (h : ∀ i : Fin n, r (f i.castSucc) (f i.succ))
    (d : Nat) : ∀ (i j : Fin (n+1)), i.val+d.succ=j.val → r (f i) (f j) := by
  induction d with
  | zero => intro i j he; exact adjStep r f h he
  | succ d ih =>
    intro i j he
    have e : (i.val+d.succ).succ = j.val := he
    have hb : i.val+d.succ < n+1 := Nat.lt_trans (Nat.lt_of_succ_le (Nat.le_of_eq e)) j.isLt
    let k : Fin (n+1) := ⟨i.val+d.succ,hb⟩
    exact trans _ _ _ (ih i k rfl) (adjStep r f h e)

theorem liftRelation {n : Nat} {α : Type u} (r : α → α → Prop)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (f : Fin (n+1) → α) :
    (∀ i j : Fin (n+1), i < j → r (f i) (f j)) ↔ ∀ i : Fin n, r (f i.castSucc) (f i.succ) := by
  constructor
  · intro h i; exact h _ _ (Nat.lt_succ_self i.val)
  · intro h i j hij
    obtain ⟨d,e⟩ := Nat.le.dest hij
    exact relationGap r trans f h d i j ((Nat.succ_add i.val d).symm.trans e)

theorem strictMonoSucc : ∀ {n : Nat} {α : Type u} [Preorder α] {f : Fin (n+1) → α},
    (∀ ⦃i j : Fin (n+1)⦄, i.val < j.val → f i < f j) ↔ ∀ i : Fin n, f i.castSucc < f i.succ := by
  intro n α inst f
  exact liftRelation (· < ·) (fun _ _ _ => lt_trans) f

theorem strictAntiSucc : ∀ {n : Nat} {α : Type u} [Preorder α] {f : Fin (n+1) → α},
    (∀ ⦃i j : Fin (n+1)⦄, i.val < j.val → f j < f i) ↔ ∀ i : Fin n, f i.succ < f i.castSucc := by
  intro n α inst f
  exact liftRelation (fun a b => b < a) (fun _ _ _ h₁ h₂ => lt_trans h₂ h₁) f

theorem monoSucc : ∀ {n : Nat} {α : Type u} [Preorder α] {f : Fin (n+1) → α},
    (∀ ⦃i j : Fin (n+1)⦄, i.val ≤ j.val → f i ≤ f j) ↔ ∀ i : Fin n, f i.castSucc ≤ f i.succ := by
  intro n α inst f
  constructor
  · intro h i; exact h (Nat.le_succ i.val)
  · intro h i j hij
    cases Nat.eq_or_lt_of_le hij with
    | inl e =>
      have same : i = j := Fin.eq_of_val_eq e
      cases same
      exact le_rfl
    | inr e => exact (liftRelation (· ≤ ·) (fun _ _ _ => le_trans) f).mpr h i j e

theorem antiSucc : ∀ {n : Nat} {α : Type u} [Preorder α] {f : Fin (n+1) → α},
    (∀ ⦃i j : Fin (n+1)⦄, i.val ≤ j.val → f j ≤ f i) ↔ ∀ i : Fin n, f i.succ ≤ f i.castSucc := by
  intro n α inst f
  constructor
  · intro h i; exact h (Nat.le_succ i.val)
  · intro h i j hij
    cases Nat.eq_or_lt_of_le hij with
    | inl e =>
      have same : i = j := Fin.eq_of_val_eq e
      cases same
      exact le_rfl
    | inr e =>
      exact (liftRelation (fun a b => b ≤ a) (fun _ _ _ h₁ h₂ => le_trans h₂ h₁) f).mpr h i j e

end Peanlib.CloudFinSuccOrder
#print axioms Peanlib.CloudFinSuccOrder.predBound
#print axioms Peanlib.CloudFinSuccOrder.adjStep
#print axioms Peanlib.CloudFinSuccOrder.relationGap
#print axioms Peanlib.CloudFinSuccOrder.liftRelation
#print axioms Peanlib.CloudFinSuccOrder.strictMonoSucc
#print axioms Peanlib.CloudFinSuccOrder.strictAntiSucc
#print axioms Peanlib.CloudFinSuccOrder.monoSucc
#print axioms Peanlib.CloudFinSuccOrder.antiSucc
