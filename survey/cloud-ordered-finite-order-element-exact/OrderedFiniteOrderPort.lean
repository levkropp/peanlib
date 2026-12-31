import FiniteOrderPort
import ZeroPower
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudOrderedFiniteOrder
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteOrder
universe u
section Semiring
variable {R:Type u} [g:Semiring R] [o:LinearOrder R] [s:IsStrictOrderedRing R]
local instance (priority:=4000) cleanPO : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanMWZ : MonoidWithZero R := g.toMonoidWithZero
local instance (priority:=4000) cleanM : Monoid R := cleanMWZ.toMonoid
local instance (priority:=4000) cleanL : PosMulStrictMono R := s.toPosMulStrictMono
local instance (priority:=4000) cleanR : MulPosStrictMono R := s.toMulPosStrictMono
local instance (priority:=4000) cleanZO : ZeroLEOneClass R := s.toZeroLEOneClass
local instance (priority:=4000) weakRight : MulPosMono R where
  mul_le_mul_of_nonneg_right c hc a b hab := by
    by_cases he:c=0
    · subst c;rw [mul_zero,mul_zero]
    · by_cases eq:a=b
      · subst b;exact le_rfl
      · exact le_of_lt (mul_lt_mul_of_pos_right (lt_of_le_of_ne hab eq) (lt_of_le_of_ne hc (fun h=>he h.symm)))

theorem finNonnegEqOne {a:R} (ha0:0≤a) (h:IsOfFinOrder a) : a=1 := by
  obtain ⟨n,hn,he⟩:=finMulIff.mp h
  rcases o.le_total a 1 with e|e
  · by_cases eq:a=1
    · exact eq
    · have hlt:=lt_of_le_of_ne e eq
      have q:=Peanlib.CloudZeroPower.baseLt hlt ha0 (Nat.ne_of_gt hn)
      rw [onePowRec,he] at q
      exact False.elim (lt_irrefl _ q)
  · by_cases eq:a=1
    · exact eq
    · have hlt:=lt_of_le_of_ne e (fun h=>eq h.symm)
      have q:=Peanlib.CloudZeroPower.baseLt hlt (ZeroLEOneClass.zero_le_one : (0:R)≤1) (Nat.ne_of_gt hn)
      rw [onePowRec,he] at q
      exact False.elim (lt_irrefl _ q)

end Semiring
section Ring
variable {R:Type u} [g:Ring R] [o:LinearOrder R] [s:IsStrictOrderedRing R]
local instance (priority:=4000) cleanPORing : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanSemi : Semiring R := g.toSemiring
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
theorem finNonposEqNegOne {a:R} (ha0:a≤0) (h:IsOfFinOrder a) : a= -1 := by
  have ha : 0≤-a := by
    have e:=s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left a 0 ha0 (-a)
    rw [add_neg_cancel,zero_add] at e; exact e
  obtain ⟨n,hn,he⟩:=finMulIff.mp h
  have sq:(-a)^2=a^2 := by rw [pow_succ,pow_one,pow_succ,pow_one,neg_mul,mul_neg,neg_neg]
  have w : (-a)^(2*n)=1 := by
    rw [powMulRecMul,sq,←powMulRecMul,Nat.mul_comm,powMulRecMul,he,onePowRec]
  have e:=finNonnegEqOne ha (finMulIff.mpr ⟨2*n,Nat.mul_pos (by decide) hn,w⟩)
  exact (neg_neg a).symm.trans (congrArg Neg.neg e)
end Ring
end Peanlib.CloudOrderedFiniteOrder
