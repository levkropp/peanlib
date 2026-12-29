-- Source-only full original finite iterate candidates; not yet stock checked.
import ArchDraft
import Mathlib.Order.SuccPred.Basic
namespace Peanlib.CloudSuccPredStability
open Function Order Peanlib.SuccPredArchDraft
universe u
set_option maxHeartbeats 0

private theorem itStep {α : Type u} (f : α → α) (n : Nat) (x : α) :
    f^[n.succ] x = f (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

section Succ
variable {α : Type u} [Preorder α] [SuccOrder α] {a : α}

theorem leSuccIterate (k : Nat) (x : α) : x ≤ succ^[k] x :=
  iterateLE succ SuccOrder.le_succ x k

theorem maxIterateLT {n m : Nat} (eq : succ^[n] a = succ^[m] a)
    (lt : n < m) : IsMax (succ^[n] a) := by
  apply SuccOrder.max_of_succ_le
  have h := iterateIntervalLE succ SuccOrder.le_succ a (Nat.succ_le_of_lt lt)
  rw [itStep] at h
  exact le_trans h (le_of_eq eq.symm)

theorem maxIterateNE {n m : Nat} (eq : succ^[n] a = succ^[m] a)
    (ne : n ≠ m) : IsMax (succ^[n] a) := by
  cases Nat.lt_or_ge n m with
  | inl h => exact maxIterateLT eq h
  | inr h =>
    have hm : m < n := Nat.lt_of_le_of_ne h (Ne.symm ne)
    exact eq.symm ▸ maxIterateLT eq.symm hm
end Succ

section Pred
variable {α : Type u} [Preorder α] [PredOrder α] {a : α}

theorem predIterateLE (k : Nat) (x : α) : pred^[k] x ≤ x :=
  iterateGE pred PredOrder.pred_le x k

theorem minIterateLT {n m : Nat} (eq : pred^[n] a = pred^[m] a)
    (lt : n < m) : IsMin (pred^[n] a) := by
  apply PredOrder.min_of_le_pred
  have h := iterateIntervalGE pred PredOrder.pred_le a (Nat.succ_le_of_lt lt)
  rw [itStep] at h
  exact le_trans (le_of_eq eq) h

theorem minIterateNE {n m : Nat} (eq : pred^[n] a = pred^[m] a)
    (ne : n ≠ m) : IsMin (pred^[n] a) := by
  cases Nat.lt_or_ge n m with
  | inl h => exact minIterateLT eq h
  | inr h =>
    have hm : m < n := Nat.lt_of_le_of_ne h (Ne.symm ne)
    exact eq.symm ▸ minIterateLT eq.symm hm
end Pred
end Peanlib.CloudSuccPredStability
