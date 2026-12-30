import ArchDraft
import Mathlib.Order.Interval.Set.Monotone
namespace Peanlib.CloudSuccBound
open Order Peanlib.SuccPredArchDraft
universe u
variable {α : Type u} [ord : LinearOrder α]
local instance (priority:=3000) suppliedPartial : PartialOrder α := ord.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder α := ord.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE α := ord.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT α := ord.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecEq : DecidableEq α := ord.toDecidableEq
set_option maxHeartbeats 0

section Succ
variable [SuccOrder α] [IsSuccArchimedean α] [OrderBot α]
theorem strictLowerBound {n:α} {φ:α→α}
    (hφ : ∀ ⦃a:α⦄, a≤n → ∀ ⦃b:α⦄, b≤n → a<b → φ a<φ b) :
    ∀ m≤n,m≤φ m := by
  intro m
  exact recBot (p:=fun j=>j≤n→j≤φ j) (fun _=>bot_le) (fun k ih hkn=>by
    have hk : k≤n := le_trans (SuccOrder.le_succ k) hkn
    by_cases e : succ k=k
    · rw [e]
      exact ih hk
    · have hs : k<succ k := lt_of_le_of_ne (SuccOrder.le_succ k) (fun q=>e q.symm)
      exact SuccOrder.succ_le_of_lt (lt_of_le_of_lt (ih hk) (hφ hk hkn hs))) m
end Succ

section Pred
variable [PredOrder α] [IsPredArchimedean α] [OrderTop α]
theorem strictUpperBound {n:α} {φ:α→α}
    (hφ : ∀ ⦃a:α⦄, n≤a → ∀ ⦃b:α⦄, n≤b → a<b → φ a<φ b) :
    ∀ m,n≤m→φ m≤m := by
  intro m
  apply recPred (m:=⊤) (P:=fun j _=>n≤j→φ j≤j)
  · exact fun _=>le_top
  · intro k _ ih hnk
    have hk : n≤k := le_trans hnk (PredOrder.pred_le k)
    by_cases e : pred k=k
    · rw [e]
      exact ih hk
    · have hs : pred k<k := lt_of_le_of_ne (PredOrder.pred_le k) e
      exact PredOrder.le_pred_of_lt (lt_of_lt_of_le (hφ hnk hk hs) (ih hk))
  · exact le_top
end Pred
end Peanlib.CloudSuccBound
