import RangeFoldPort
import Mathlib.Algebra.Order.Ring.Abs
namespace Peanlib.CloudGeomLipschitz
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGeomRange Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
def geomC {R:Type u} [CommRing R] (a b:R) : Nat→R
  | 0=>1
  | n+1=>a*geomC a b n+b^(n+1)
private theorem geomEqSum {R:Type u} [CommRing R] (a b:R) (n:Nat) :
    geomC a b n=sumCF (fun i=>a^i*b^(n-i)) (n+1) := by
  refine propagate (fun k=>geomC a b k=sumCF (fun i=>a^i*b^(k-i)) (k+1)) ?_ ?_ n
  · change (1:R)=sumCF (fun i=>a^i*b^(0-i)) 1
    rw [sumSucc]
    change 1=a^0*b^(0-0)+0
    rw [Nat.sub_zero,pow_zero,pow_zero,one_mul,add_zero]
  · intro k ih
    rw [geomC,ih]
    have e:=geom2LeftSucc a b (k+1)
    rw [show k+1-1=k from rfl] at e
    exact (add_comm _ _).trans e.symm
section Difference
variable {R:Type u} [g:CommRing R]
local instance (priority:=4000) cleanNeg : Neg R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
theorem powSubGeom (a b:R) (n:Nat) :
    a^(n+1)-b^(n+1)=(a-b)*geomC a b n := by
  rw [geomEqSum]
  have e:=commGeom2Mul a b (n+1)
  rw [show n+1-1=n from rfl] at e
  exact e.symm.trans (mul_comm _ _)
end Difference
section Order
variable {R:Type u} [g:CommRing R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := l.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := l.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE R := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := l.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanDecLE : DecidableLE R := l.toDecidableLE
local instance (priority:=4000) cleanMax : Max R := l.toMax
local instance (priority:=4000) cleanNegO : Neg R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubO : Sub R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toRing.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
def absC (a:R) : R := max a (-a)
private theorem total (a b:R) : a≤b∨b≤a := by
  cases @lt_trichotomy R l a b with
  | inl h=>exact Or.inl h.le
  | inr h=>cases h with
    | inl h=>exact Or.inl (le_of_eq h)
    | inr h=>exact Or.inr h.le
private theorem maxRight {a b:R} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxLeft {a b:R} (h:b≤a) : max a b=a := by
  by_cases h':a≤b
  · exact (maxRight h').trans (le_antisymm h h')
  · rw [l.max_def,if_neg h']
private theorem leMaxLeft (a b:R) : a≤max a b := by
  cases total a b with
  | inl h=>rw [maxRight h];exact h
  | inr h=>rw [maxLeft h]
private theorem leMaxRight (a b:R) : b≤max a b := by
  cases total a b with
  | inl h=>rw [maxRight h]
  | inr h=>rw [maxLeft h];exact h
private theorem maxBound {a b c:R} (h:a≤c) (j:b≤c) : max a b≤c := by
  cases total a b with
  | inl h=>rw [maxRight h];exact j
  | inr h=>rw [maxLeft h];exact ‹a≤c›
variable [s:IsOrderedRing R]
private theorem plus (a:R) {b c:R} (h:b≤c) : a+b≤a+c := s.toIsOrderedAddMonoid.add_le_add_right _ _ h a
private theorem plusR (a:R) {b c:R} (h:b≤c) : b+a≤c+a := s.toIsOrderedAddMonoid.add_le_add_left _ _ h a
private theorem plusBoth {a b c d:R} (h:a≤b) (j:c≤d) : a+c≤b+d := le_trans (plusR _ h) (plus _ j)
private theorem nonnegAdd {a b:R} (ha:0≤a) (hb:0≤b) : 0≤a+b := by
  have e:=plus a hb
  rw [add_zero] at e
  exact le_trans ha e
private theorem negAnti {a b:R} (h:a≤b) : -b≤ -a := by
  have h1:=plus (-a) h
  rw [neg_add_cancel] at h1
  have h2:=plus (-b) h1
  rw [add_zero,←add_assoc,add_comm (-b) (-a),add_assoc,neg_add_cancel,add_zero] at h2
  exact h2
private theorem absOfNonneg {a:R} (h:0≤a) : absC a=a := by
  have e := negAnti h
  rw [neg_zero] at e
  exact maxLeft (le_trans e h)
private theorem absOfNonpos {a:R} (h:a≤0) : absC a= -a := by
  have e := negAnti h
  rw [neg_zero] at e
  exact maxRight (le_trans h e)
private theorem absNN (a:R) : 0≤absC a := by
  cases total 0 a with
  | inl h=>rw [absOfNonneg h];exact h
  | inr h=>
    rw [absOfNonpos h]
    have e:=negAnti h
    rwa [neg_zero] at e
private theorem absZero : absC (0:R)=0 := absOfNonneg le_rfl
private theorem absOne : absC (1:R)=1 := absOfNonneg s.toZeroLEOneClass.zero_le_one
private theorem absTriangle (a b:R) : absC (a+b)≤absC a+absC b := by
  apply maxBound
  · exact plusBoth (leMaxLeft _ _) (leMaxLeft _ _)
  · rw [neg_add_rev,add_comm (-b) (-a)]
    exact plusBoth (leMaxRight _ _) (leMaxRight _ _)
private theorem nonnegMul {a b:R} (ha:0≤a) (hb:0≤b) : 0≤a*b := by
  have h:a*0≤a*b:=mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h
private theorem absProduct (a b:R) : absC (a*b)=absC a*absC b := by
  cases total 0 a with
  | inl ha=>
    cases total 0 b with
    | inl hb=>rw [absOfNonneg ha,absOfNonneg hb,absOfNonneg (nonnegMul ha hb)]
    | inr hb=>
      have h:a*b≤a*0:=mul_le_mul_of_nonneg_left hb ha
      rw [mul_zero] at h
      rw [absOfNonneg ha,absOfNonpos hb,absOfNonpos h,mul_neg]
  | inr ha=>
    cases total 0 b with
    | inl hb=>
      have h:a*b≤0*b:=mul_le_mul_of_nonneg_right ha hb
      rw [zero_mul] at h
      rw [absOfNonpos ha,absOfNonneg hb,absOfNonpos h,neg_mul]
    | inr hb=>
      have ha':0≤ -a:=by have e:=negAnti ha;rwa [neg_zero] at e
      have hb':0≤ -b:=by have e:=negAnti hb;rwa [neg_zero] at e
      have e:(-a)*(-b)=a*b:=by rw [neg_mul,mul_neg,neg_neg]
      have h:=nonnegMul ha' hb'
      rw [e] at h
      rw [absOfNonpos ha,absOfNonpos hb,absOfNonneg h,e]
private theorem absPower (a:R) (n:Nat) : absC (a^n)=absC a^n := by
  refine propagate (fun k=>absC (a^k)=absC a^k) ?_ ?_ n
  · rw [pow_zero,pow_zero];exact absOne
  · intro k ih;rw [pow_succ,pow_succ,absProduct,ih]
private theorem natNN (n:Nat) : 0≤(n:R) := by
  refine propagate (fun k=>0≤(k:R)) ?_ ?_ n
  · rw [Nat.cast_zero]
  · intro k ih;rw [Nat.cast_succ];exact nonnegAdd ih s.toZeroLEOneClass.zero_le_one
private theorem powNN (a:R) (ha:0≤a) (n:Nat) : 0≤a^n := by
  refine propagate (fun k=>0≤a^k) ?_ ?_ n
  · rw [pow_zero];exact s.toZeroLEOneClass.zero_le_one
  · intro k ih;rw [pow_succ];exact nonnegMul ih ha
private theorem powMono {a b:R} (ha:0≤a) (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ a k,pow_succ b k]
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left h (powNN b (le_trans ha h) k))
theorem absGeomBound (a b:R) (n:Nat) :
    absC (geomC a b n)≤((n+1:Nat):R)*(max (absC a) (absC b))^n := by
  let M:=max (absC a) (absC b)
  -- Explicit parentheses are important: the maximum itself is exponentiated.
  change absC (geomC a b n)≤((n+1:Nat):R)*M^n
  have hm:0≤M:=le_trans (absNN a) (leMaxLeft _ _)
  refine propagate (fun k=>absC (geomC a b k)≤((k+1:Nat):R)*M^k) ?_ ?_ n
  · rw [geomC,absOne,Nat.zero_add,Nat.cast_one,pow_zero,one_mul]
  · intro k ih
    calc
      absC (geomC a b (k+1))≤absC (a*geomC a b k)+absC (b^(k+1)) := absTriangle _ _
      _=absC a*absC (geomC a b k)+absC b^(k+1) := by rw [absProduct,absPower]
      _≤absC a*(((k+1:Nat):R)*M^k)+M^(k+1) :=
        plusBoth (mul_le_mul_of_nonneg_left ih (absNN a)) (powMono (absNN b) (leMaxRight _ _) _)
      _≤M*(((k+1:Nat):R)*M^k)+M^(k+1) :=
        plusR _ (mul_le_mul_of_nonneg_right (leMaxLeft _ _) (nonnegMul (natNN _) (powNN M hm _)))
      _=((k+1+1:Nat):R)*M^(k+1) := by
        have e:M*(((k+1:Nat):R)*M^k)=((k+1:Nat):R)*(M^k*M):=by
          conv_lhs=>simp only [mul_assoc,mul_comm,mul_left_comm]
          conv_rhs=>simp only [mul_assoc,mul_comm,mul_left_comm]
        rw [e,←pow_succ M k,Nat.cast_succ (k+1),add_mul,one_mul]
theorem absPowSubBound (a b:R) (n:Nat) :
    absC (a^n-b^n)≤absC (a-b)*(n:R)*(max (absC a) (absC b))^(n-1) := by
  cases n with
  | zero=>rw [pow_zero,pow_zero,sub_self,absZero,Nat.cast_zero,mul_zero,zero_mul]
  | succ n=>
    rw [powSubGeom,absProduct]
    have e : n+1-1=n:=rfl
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left (absGeomBound a b n) (absNN _)
end Order

section OriginalOrder
variable {R:Type u} [g:CommRing R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartialQ : PartialOrder R := l.toPartialOrder
local instance (priority:=4000) cleanMaxQ : Max R := l.toMax
local instance (priority:=4000) cleanNegQ : Neg R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubQ : Sub R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
variable (a b:R) (n:Nat) [IsOrderedRing R]
theorem exactAbsGeomBound :
    absC (geomC a b n)≤((n:R)+1)*(max (absC a) (absC b))^n := by
  rw [←Nat.cast_succ]
  exact absGeomBound a b n
theorem exactAbsPowSubBound :
    absC (a^n-b^n)≤absC (a-b)*(n:R)*(max (absC a) (absC b))^(n-1) :=
  absPowSubBound a b n
end OriginalOrder

end Peanlib.CloudGeomLipschitz
#print axioms Peanlib.CloudGeomLipschitz.powSubGeom
#print axioms Peanlib.CloudGeomLipschitz.absGeomBound
#print axioms Peanlib.CloudGeomLipschitz.absPowSubBound

#print axioms Peanlib.CloudGeomLipschitz.exactAbsGeomBound
#print axioms Peanlib.CloudGeomLipschitz.exactAbsPowSubBound
