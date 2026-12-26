import FinsetRangeLaws
open Peanlib.FinsetRangeLaws
namespace Peanlib.FinsetRangeTsub
universe u
variable {M:Type u} [AddCommMonoid M] [PartialOrder M] [Sub M] [OrderedSub M] [AddLeftMono M] [AddLeftReflectLE M] [ExistsAddOfLE M]

theorem tsubOfAddCF (a b c:M)(h:a=b+c):a-b=c := by
  apply le_antisymm
  · apply (OrderedSub.tsub_le_iff_right a b c).mpr
    exact le_of_eq (h.trans (add_comm b c))
  · have hle : a≤(a-b)+b := (OrderedSub.tsub_le_iff_right a b (a-b)).mp (le_refl _)
    have hh : b+c≤b+(a-b) := h ▸ ((add_comm (a-b) b) ▸ hle)
    exact AddLeftReflectLE.le_of_add_le_add_left hh

theorem exact_sum_range_tsub {f:Nat→M}(h:Monotone f)(n:Nat):sumRangeCF (fun i=>f (i+1)-f i) n=f n-f 0 := by
  apply exact_sum_range_induction _ (fun i=>f i-f 0)
  · exact tsubOfAddCF _ _ 0 (add_zero _).symm
  · intro k hk
    have h1 : f k≤f (k+1) := h (Nat.le_succ _)
    have h2 : f 0≤f k := h (Nat.zero_le _)
    obtain ⟨x,hx⟩ := ExistsAddOfLE.exists_add_of_le h2
    obtain ⟨y,hy⟩ := ExistsAddOfLE.exists_add_of_le h1
    have e : f (k+1)=f 0+(x+y) := hy.trans ((congrArg (·+y) hx).trans (add_assoc _ _ _))
    rw [tsubOfAddCF _ _ _ e,tsubOfAddCF _ _ _ hx,tsubOfAddCF _ _ _ hy]
end Peanlib.FinsetRangeTsub
#print axioms Peanlib.FinsetRangeTsub.exact_sum_range_tsub
#print axioms tsub_eq_of_eq_add
#print axioms tsub_add_eq_add_tsub
#print axioms add_tsub_cancel_of_le

#print axioms Peanlib.FinsetRangeTsub.tsubOfAddCF
