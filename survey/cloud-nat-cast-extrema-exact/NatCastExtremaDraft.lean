import NatCastOrderPort
import Mathlib.Data.Nat.Cast.Order.Ring
namespace Peanlib.CloudNatCastExtrema
open Peanlib.CloudNatCastOrder
universe u
set_option maxHeartbeats 0
section Linear
variable {α : Type u} [Semiring α] [l : LinearOrder α]
local instance (priority:=3000) suppliedPartial : PartialOrder α := l.toPartialOrder
local instance (priority:=3000) suppliedPre : Preorder α := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE α := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT α := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedMin : Min α := l.toMin
local instance (priority:=3000) suppliedMax : Max α := l.toMax
variable [strict : IsStrictOrderedRing α]
local instance (priority:=3000) suppliedOrderedAdd : IsOrderedAddMonoid α :=
  strict.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
local instance (priority:=3000) suppliedAddLeftMono : AddLeftMono α := IsOrderedAddMonoid.toAddLeftMono
local instance (priority:=3000) suppliedZeroLEOne : ZeroLEOneClass α := strict.toZeroLEOneClass
theorem minCast (m n : Nat) : ((min m n : Nat) : α)=min (m:α) (n:α) := by
  have native : min m n = @ite Nat (m≤n) (Nat.decLe m n) m n := rfl
  rw [native,l.min_def]
  by_cases h : m≤n
  · rw [if_pos h,if_pos ((monoCast (α:=α)) h)]
  · have ba : n≤m := Nat.le_of_not_ge h
    rw [if_neg h]
    have bR : (n:α)≤(m:α) := (monoCast (α:=α)) ba
    cases l.toDecidableLE (m:α) (n:α) with
    | isTrue hR =>
      rw [if_pos hR]
      exact l.toPartialOrder.le_antisymm _ _ bR hR
    | isFalse hR => rw [if_neg hR]
theorem maxCast (m n : Nat) : ((max m n : Nat) : α)=max (m:α) (n:α) := by
  have native : max m n = @ite Nat (m≤n) (Nat.decLe m n) n m := rfl
  rw [native,l.max_def]
  by_cases h : m≤n
  · rw [if_pos h,if_pos ((monoCast (α:=α)) h)]
  · have ba : n≤m := Nat.le_of_not_ge h
    rw [if_neg h]
    have bR : (n:α)≤(m:α) := (monoCast (α:=α)) ba
    cases l.toDecidableLE (m:α) (n:α) with
    | isTrue hR =>
      rw [if_pos hR]
      exact l.toPartialOrder.le_antisymm _ _ hR bR
    | isFalse hR => rw [if_neg hR]
end Linear

section Abs
variable {R:Type u} [r:Ring R] [Lattice R] [IsOrderedRing R]
local instance (priority:=3000) suppliedNeg : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
theorem absCast (n : Nat) : (n:R) ⊔ (-(n:R))=(n:R) := by
  have h : 0≤(n:R) := castNonneg n
  have h' := IsOrderedAddMonoid.add_le_add_right 0 (n:R) h (-(n:R))
  rw [add_zero,neg_add_cancel] at h'
  exact le_antisymm (sup_le le_rfl (le_trans h' h)) le_sup_left
theorem absOfNat (n : Nat) [n.AtLeastTwo] : (OfNat.ofNat n:R) ⊔ (-(OfNat.ofNat n:R))=(OfNat.ofNat n:R) := absCast n
end Abs
end Peanlib.CloudNatCastExtrema
