import GroupedPort
import Mathlib.Data.Nat.Cast.Order.Basic

namespace Peanlib.CloudNatCastOrder
open Peanlib.CloudFinSuccOrder
universe u

variable {α : Type u} [AddMonoidWithOne α] [PartialOrder α]
  [AddLeftMono α] [ZeroLEOneClass α]

-- For all m<=n, inspect the entire finite prefix [0,n] of the supplied
-- natural cast. The PA-certified finite-index predecessor transport
-- proves arbitrary adjacent order propagation, not just a bounded sample.
theorem monoCast : Monotone (Nat.cast : Nat → α) := by
  intro m n hmn
  let f : Fin (n+1) → α := fun i => (i.val : α)
  have step : ∀ i : Fin n, f i.castSucc ≤ f i.succ := by
    intro i
    change (i.val : α) ≤ (i.val.succ : α)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right ZeroLEOneClass.zero_le_one
  let a : Fin (n+1) := ⟨m, Nat.lt_succ_of_le hmn⟩
  let b : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
  exact (monoSucc (f:=f)).mpr step (i:=a) (j:=b) hmn

theorem castNonneg (n : Nat) : 0 ≤ (n : α) := by
  have h := (monoCast (α:=α)) (Nat.zero_le n)
  rw [Nat.cast_zero] at h
  exact h

theorem ofNatNonneg (n : Nat) [Nat.AtLeastTwo n] : 0 ≤ (OfNat.ofNat n : α) :=
  castNonneg n

section Nontrivial
variable [NeZero (1 : α)]
theorem castAddOnePos (n : Nat) : 0 < (n : α) + 1 := by
  have onePos : (0 : α) < 1 := lt_of_le_of_ne ZeroLEOneClass.zero_le_one
    (fun h => NeZero.ne 1 h.symm)
  have h := (monoCast (α:=α)) (show 1 ≤ n+1 from Nat.succ_le_succ (Nat.zero_le n))
  have hOne : ((1 : Nat) : α) = 1 := by
    rw [Nat.cast_succ, Nat.cast_zero, zero_add]
  rw [hOne, Nat.cast_succ] at h
  exact lt_of_lt_of_le onePos h

theorem castPos {n : Nat} : (0 : α) < n ↔ 0 < n := by
  cases n with
  | zero =>
    rw [Nat.cast_zero]
    exact ⟨fun h => False.elim (lt_irrefl _ h),fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n =>
    rw [Nat.cast_succ]
    exact ⟨fun _ => Nat.succ_pos _,fun _ => castAddOnePos n⟩
end Nontrivial

variable [CharZero α]

theorem strictMonoCast : StrictMono (Nat.cast : Nat → α) := by
  intro m n h
  exact lt_of_le_of_ne ((monoCast (α:=α)) (Nat.le_of_lt h))
    (fun he => Nat.ne_of_lt h (CharZero.cast_injective he))

theorem castLe {m n : Nat} : (m : α) ≤ n ↔ m ≤ n := by
  constructor
  · intro h
    cases Nat.lt_or_ge n m with
    | inl hl => exact False.elim (not_le_of_gt ((strictMonoCast (α:=α)) hl) h)
    | inr hg => exact hg
  · intro h; exact (monoCast (α:=α)) h

theorem castLt {m n : Nat} : (m : α) < n ↔ m < n := by
  constructor
  · intro h
    cases Nat.lt_or_ge m n with
    | inl hl => exact hl
    | inr hg => exact False.elim (not_le_of_gt h ((monoCast (α:=α)) hg))
  · intro h; exact (strictMonoCast (α:=α)) h

theorem castOne : ((1 : Nat) : α) = 1 := by
  rw [Nat.cast_succ, Nat.cast_zero, zero_add]

theorem oneLtCast {n : Nat} : 1 < (n : α) ↔ 1 < n := by rw [← castOne]; exact castLt

theorem oneLeCast {n : Nat} : 1 ≤ (n : α) ↔ 1 ≤ n := by rw [← castOne]; exact castLe

theorem oneLeCastNeZero {n : Nat} : 1 ≤ (n : α) ↔ n ≠ 0 := by
  constructor
  · intro h hz
    subst n
    exact Nat.not_succ_le_zero _ (oneLeCast.mp h)
  · intro h
    exact oneLeCast.mpr (Nat.pos_of_ne_zero h)

theorem castLtOne {n : Nat} : (n : α) < 1 ↔ n = 0 := by
  rw [← castOne]
  exact castLt.trans ⟨fun h => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),
    fun h => h.symm ▸ Nat.succ_pos 0⟩

theorem castLeOne {n : Nat} : (n : α) ≤ 1 ↔ n ≤ 1 := by
  rw [← castOne]; exact castLe

theorem castNonpos {n : Nat} : (n : α) ≤ 0 ↔ n = 0 := by
  rw [← (Nat.cast_zero (R:=α))]
  exact castLe.trans ⟨Nat.eq_zero_of_le_zero, fun h => h.symm ▸ Nat.le_refl 0⟩

theorem ofNatLeCast {m n : Nat} [Nat.AtLeastTwo m] :
    (OfNat.ofNat m : α) ≤ n ↔ (OfNat.ofNat m : Nat) ≤ n := castLe

theorem ofNatLtCast {m n : Nat} [Nat.AtLeastTwo m] :
    (OfNat.ofNat m : α) < n ↔ (OfNat.ofNat m : Nat) < n := castLt

theorem castLeOfNat {m n : Nat} [Nat.AtLeastTwo n] :
    (m : α) ≤ (OfNat.ofNat n : α) ↔ m ≤ OfNat.ofNat n := castLe

theorem castLtOfNat {m n : Nat} [Nat.AtLeastTwo n] :
    (m : α) < (OfNat.ofNat n : α) ↔ m < OfNat.ofNat n := castLt

theorem oneLtOfNat {n : Nat} [Nat.AtLeastTwo n] : 1 < (OfNat.ofNat n : α) :=
  oneLtCast.mpr (Nat.AtLeastTwo.one_lt (n:=n))

theorem oneLeOfNat {n : Nat} [Nat.AtLeastTwo n] : 1 ≤ (OfNat.ofNat n : α) :=
  oneLeCast.mpr (Nat.le_of_lt (Nat.AtLeastTwo.one_lt (n:=n)))

theorem notOfNatLeOne {n : Nat} [Nat.AtLeastTwo n] : ¬ (OfNat.ofNat n : α) ≤ 1 :=
  fun h => Nat.not_le_of_lt (Nat.AtLeastTwo.one_lt (n:=n)) (castLeOne.mp h)

theorem notOfNatLtOne {n : Nat} [Nat.AtLeastTwo n] : ¬ (OfNat.ofNat n : α) < 1 :=
  fun h => (notOfNatLeOne (α:=α) (n:=n)) (le_of_lt h)

theorem ofNatLe {m n : Nat} [Nat.AtLeastTwo n] [Nat.AtLeastTwo m] :
    (OfNat.ofNat m : α) ≤ (OfNat.ofNat n : α) ↔
      (OfNat.ofNat m : Nat) ≤ OfNat.ofNat n := castLe

theorem ofNatLt {m n : Nat} [Nat.AtLeastTwo n] [Nat.AtLeastTwo m] :
    (OfNat.ofNat m : α) < (OfNat.ofNat n : α) ↔
      (OfNat.ofNat m : Nat) < OfNat.ofNat n := castLt

end Peanlib.CloudNatCastOrder
#print axioms Peanlib.CloudNatCastOrder.monoCast
#print axioms Peanlib.CloudNatCastOrder.castNonneg
#print axioms Peanlib.CloudNatCastOrder.ofNatNonneg
#print axioms Peanlib.CloudNatCastOrder.castAddOnePos
#print axioms Peanlib.CloudNatCastOrder.castPos
#print axioms Peanlib.CloudNatCastOrder.strictMonoCast
#print axioms Peanlib.CloudNatCastOrder.castLe
#print axioms Peanlib.CloudNatCastOrder.castLt
#print axioms Peanlib.CloudNatCastOrder.oneLtCast
#print axioms Peanlib.CloudNatCastOrder.oneLeCast
#print axioms Peanlib.CloudNatCastOrder.oneLeCastNeZero
#print axioms Peanlib.CloudNatCastOrder.castLtOne
#print axioms Peanlib.CloudNatCastOrder.castLeOne
#print axioms Peanlib.CloudNatCastOrder.castNonpos
#print axioms Peanlib.CloudNatCastOrder.ofNatLeCast
#print axioms Peanlib.CloudNatCastOrder.ofNatLtCast
#print axioms Peanlib.CloudNatCastOrder.castLeOfNat
#print axioms Peanlib.CloudNatCastOrder.castLtOfNat
#print axioms Peanlib.CloudNatCastOrder.oneLtOfNat
#print axioms Peanlib.CloudNatCastOrder.oneLeOfNat
#print axioms Peanlib.CloudNatCastOrder.notOfNatLeOne
#print axioms Peanlib.CloudNatCastOrder.notOfNatLtOne
#print axioms Peanlib.CloudNatCastOrder.ofNatLe
#print axioms Peanlib.CloudNatCastOrder.ofNatLt
