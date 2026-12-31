import WordPort
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
namespace Peanlib.CloudOrderTorsion
open Peanlib.CloudNatCastMapPrime
universe u
section Mul
variable {A:Type u} [Monoid A] [o:LinearOrder A] [MulLeftStrictMono A] [MulRightStrictMono A]
local instance (priority:=4000) cleanP : PartialOrder A := o.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder A := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanL : LE A := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanT : LT A := o.toPartialOrder.toPreorder.toLT
private theorem strictPower {a b:A} (h:a<b) (n:Nat):a^(n+1)<b^(n+1) := by
  refine propagate (fun n=>a^(n+1)<b^(n+1)) ?_ ?_ n
  · rw [Nat.zero_add,pow_one,pow_one];exact h
  · intro k ih
    change a^(k+1+1)<b^(k+1+1)
    rw [pow_succ a (k+1),pow_succ b (k+1)]
    exact lt_trans (mul_lt_mul_left ih a) (mul_lt_mul_right h (b^(k+1)))
theorem orderedTorsion : IsMulTorsionFree A where
  pow_left_injective n hn a b hab := by
    cases n with
    | zero=>exact False.elim (hn rfl)
    | succ k=>
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        have hu:=strictPower h k
        change a^(k+1)=b^(k+1) at hab
        rw [←hab] at hu
        exact (lt_irrefl _) hu
      · apply le_of_not_gt
        intro h
        have hu:=strictPower h k
        change a^(k+1)=b^(k+1) at hab
        rw [hab] at hu
        exact (lt_irrefl _) hu
end Mul
section Add
variable {A:Type u} [AddMonoid A] [o:LinearOrder A] [AddLeftStrictMono A] [AddRightStrictMono A]
local instance (priority:=4000) cleanPA : PartialOrder A := o.toPartialOrder
local instance (priority:=4000) cleanPreA : Preorder A := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLA : LE A := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanTA : LT A := o.toPartialOrder.toPreorder.toLT
private theorem strictSmul {a b:A} (h:a<b) (n:Nat):(n+1)•a<(n+1)•b := by
  refine propagate (fun n=>(n+1)•a<(n+1)•b) ?_ ?_ n
  · rw [Nat.zero_add,one_nsmul,one_nsmul];exact h
  · intro k ih
    change (k+1+1)•a<(k+1+1)•b
    rw [succ_nsmul a (k+1),succ_nsmul b (k+1)]
    exact lt_trans (add_lt_add_left ih a) (add_lt_add_right h ((k+1)•b))
theorem orderedAddTorsion : IsAddTorsionFree A where
  nsmul_right_injective n hn a b hab := by
    cases n with
    | zero=>exact False.elim (hn rfl)
    | succ k=>
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        have hu:=strictSmul h k
        change (k+1)•a=(k+1)•b at hab
        rw [←hab] at hu
        exact (lt_irrefl _) hu
      · apply le_of_not_gt
        intro h
        have hu:=strictSmul h k
        change (k+1)•a=(k+1)•b at hab
        rw [hab] at hu
        exact (lt_irrefl _) hu
end Add
end Peanlib.CloudOrderTorsion
