import NatCastOrderPort
import Mathlib.Data.Nat.Cast.Order.Ring
namespace Peanlib.CloudNatCastRingField
open Peanlib.CloudNatCastOrder
universe u
theorem ringNonneg {α : Type u} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n : Nat) :
    0 ≤ (n : α) := castNonneg n

theorem ringOfNatNonneg {α : Type u} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    (n : Nat) [Nat.AtLeastTwo n] : 0 ≤ (OfNat.ofNat n : α) := ringNonneg n

theorem ringPos {α : Type u} [Semiring α] [PartialOrder α] [IsOrderedRing α] [Nontrivial α]
    {n : Nat} : (0 : α) < n ↔ 0 < n := castPos

theorem ofNatPosPrime {α : Type u} [AddMonoidWithOne α] [PartialOrder α]
    [AddLeftMono α] [ZeroLEOneClass α] [NeZero (1 : α)] {n : Nat} [Nat.AtLeastTwo n] :
    0 < (OfNat.ofNat n : α) := castPos.mpr (Nat.lt_trans (Nat.succ_pos 0) Nat.AtLeastTwo.one_lt)

theorem ringOfNatPos {α : Type u} [Semiring α] [PartialOrder α] [IsOrderedRing α] [Nontrivial α]
    {n : Nat} [Nat.AtLeastTwo n] : 0 < (OfNat.ofNat n : α) := ofNatPosPrime

end Peanlib.CloudNatCastRingField
#print axioms Peanlib.CloudNatCastRingField.ringNonneg
#print axioms Peanlib.CloudNatCastRingField.ringOfNatNonneg
#print axioms Peanlib.CloudNatCastRingField.ringPos
#print axioms Peanlib.CloudNatCastRingField.ofNatPosPrime
#print axioms Peanlib.CloudNatCastRingField.ringOfNatPos
