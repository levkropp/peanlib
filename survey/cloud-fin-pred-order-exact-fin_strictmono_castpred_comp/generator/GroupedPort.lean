import Replay
import Mathlib.Order.Fin.Basic
namespace Peanlib.CloudFinPredOrder
universe u
def zeroCF (n : Nat) : Fin (n+1) :=
  ⟨0 % (n+1), Nat.mod_lt 0 (Nat.succ_pos _)⟩
abbrev NLe (a b : Nat) := (∀ k : Nat, a+k=b → False) → False
abbrev NLt (a b : Nat) := NLe a.succ b
theorem nLeToNative {a b : Nat} (h : NLe a b) : a ≤ b :=
  Decidable.byContradiction (fun no => h (fun k e => no (Nat.le.intro e)))
theorem nativeToNLe {a b : Nat} (h : a ≤ b) : NLe a b := by
  intro no
  obtain ⟨k,e⟩ := Nat.le.dest h
  exact no k e
theorem predLT {a b : Nat} (h : a.succ < b.succ) : a < b :=
  nLeToNative (fun reject => Replay.exportedNegative a b (fun lt _ => lt (nativeToNLe h) reject))
theorem predLE {a b : Nat} (h : a.succ ≤ b.succ) : a ≤ b :=
  nLeToNative (fun reject => Replay.exportedNegative a b (fun _ le => le (nativeToNLe h) reject))

theorem valNeZero {n : Nat} (a : Fin (n+1)) (h : a ≠ zeroCF n) : a.val ≠ 0 :=
  fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))

theorem strictPredComp : ∀ {n : Nat} {α : Type u} [Preorder α] {f : α → Fin (n+1)}
    (hf : ∀ a, f a ≠ zeroCF n),
    (∀ ⦃a b : α⦄, a < b → (f a).val < (f b).val) →
    (∀ ⦃a b : α⦄, a < b → (f a).val - 1 < (f b).val - 1) := by
  intro n α inst f hf hm a b h
  have hab := hm h
  cases ha : (f a).val with
  | zero => exact False.elim (valNeZero (f a) (hf a) ha)
  | succ a' =>
    cases hb : (f b).val with
    | zero => exact False.elim (valNeZero (f b) (hf b) hb)
    | succ b' =>
      rw [ha,hb] at hab
      exact predLT hab

theorem monoPredComp : ∀ {n : Nat} {α : Type u} [Preorder α] {f : α → Fin (n+1)}
    (hf : ∀ a, f a ≠ zeroCF n),
    (∀ ⦃a b : α⦄, a ≤ b → (f a).val ≤ (f b).val) →
    (∀ ⦃a b : α⦄, a ≤ b → (f a).val - 1 ≤ (f b).val - 1) := by
  intro n α inst f hf hm a b h
  have hab := hm h
  cases ha : (f a).val with
  | zero => exact False.elim (valNeZero (f a) (hf a) ha)
  | succ a' =>
    cases hb : (f b).val with
    | zero => exact False.elim (valNeZero (f b) (hf b) hb)
    | succ b' =>
      rw [ha,hb] at hab
      exact predLE hab
end Peanlib.CloudFinPredOrder
#print axioms Peanlib.CloudFinPredOrder.predLT
#print axioms Peanlib.CloudFinPredOrder.predLE
#print axioms Peanlib.CloudFinPredOrder.strictPredComp
#print axioms Peanlib.CloudFinPredOrder.monoPredComp
