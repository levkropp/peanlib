import RingSign
import Mathlib.Algebra.Order.Ring.Abs
namespace Peanlib.CloudRingAbs
open Peanlib.CompareTagExact Peanlib.CloudRingSign
universe u
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
local instance (priority:=4000) cleanNeg {A:Type u} [Ring A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [Ring A] : Zero A := (inferInstance:AddMonoid A).toZero
local instance (priority:=4000) cleanNeZeroSucc (n:Nat) : @NeZero Nat ⟨0⟩ n.succ := ⟨fun h=>Nat.noConfusion h⟩
local instance (priority:=3000) cleanNegZero {A:Type u} [Ring A] : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases k:a≤b
  · exact (maxR k).trans (le_antisymm h k)
  · rw [l.max_def,if_neg k]
private theorem leMaxL (a b:A) : a≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact h
  · rw [maxL h]
private theorem leMaxR (a b:A) : b≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
  · rw [maxL h];exact h
def rAbs {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : A := max a (-a)
private theorem absChoice {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : rAbs a=a∨rAbs a=-a := by
  obtain e|e:=totalPA a (-a)
  · exact Or.inr (maxR e)
  · exact Or.inl (maxL e)
private theorem absNeg {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : rAbs (-a)=rAbs a := by
  unfold rAbs;rw [neg_neg]
  obtain e|e:=totalPA a (-a)
  · rw [maxR e,maxL e]
  · rw [maxL e,maxR e]
private theorem negMulNegCF {A:Type u} [Ring A] (a b:A) : (-a)*(-b)=a*b := by
  rw [neg_mul,mul_neg,neg_neg]
theorem absMulSelfCF {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : rAbs a*rAbs a=a*a := by
  obtain e|e:=absChoice a
  · rw [e]
  · rw [e,negMulNegCF]
theorem sqAbsCF {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : rAbs a^2=a^2 := by
  rw [pow_two,pow_two];exact absMulSelfCF a
section Ordered
private theorem negAntiCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] {a b:A} (h:a≤b) : -b≤ -a := by
  have e:=IsOrderedAddMonoid.add_le_add_right a b h (-b)
  rw [neg_add_cancel] at e
  have q:=IsOrderedAddMonoid.add_le_add_left _ _ e (-a)
  rwa [add_assoc,add_neg_cancel,add_zero,zero_add] at q
private theorem absOfPos {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] {a:A} (h:0≤a) : rAbs a=a := by
  have e:=negAntiCF h
  rw [neg_zero] at e
  obtain p|p:=absChoice a
  · exact p
  · have q:a≤rAbs a := leMaxL a (-a)
    rw [p] at q
    exact p.trans (le_antisymm (le_trans e h) q)
private theorem absOfNeg {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] {a:A} (h:a≤0) : rAbs a=-a := by
  have e:=negAntiCF h
  rw [neg_zero] at e
  obtain p|p:=absChoice a
  · have q: -a≤rAbs a := leMaxR a (-a)
    rw [p] at q
    exact p.trans (le_antisymm (le_trans h e) q)
  · exact p
private theorem absNN {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (a:A) : 0≤rAbs a := by
  obtain e|e:=totalPA 0 a
  · rw [absOfPos e];exact e
  · rw [absOfNeg e];have h:=negAntiCF e; rwa [neg_zero] at h
theorem absOneCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] : rAbs (1:A)=1 := absOfPos ZeroLEOneClass.zero_le_one
private theorem twoVal {A:Type u} [Ring A] : (2:A)=1+1 := by
  change ((2:Nat):A)=1+1
  rw [Nat.cast_succ,Nat.cast_one]
theorem absTwoCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] : rAbs (2:A)=2 := by
  apply absOfPos
  rw [twoVal]
  have h:=IsOrderedAddMonoid.add_le_add_right 0 1 ZeroLEOneClass.zero_le_one (1:A)
  rw [add_zero] at h
  exact le_trans ZeroLEOneClass.zero_le_one h
theorem absMulCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (a b:A) : rAbs (a*b)=rAbs a*rAbs b := by
  obtain ha|ha:=totalPA 0 a <;> obtain hb|hb:=totalPA 0 b
  · rw [absOfPos ha,absOfPos hb,absOfPos (mul_nonneg ha hb)]
  · have h:=mul_le_mul_of_nonneg_left hb ha
    rw [mul_zero] at h
    rw [absOfPos ha,absOfNeg hb,absOfNeg h,mul_neg]
  · have h:=mul_le_mul_of_nonneg_right ha hb
    rw [zero_mul] at h
    rw [absOfNeg ha,absOfPos hb,absOfNeg h,neg_mul]
  · have h₁:=negAntiCF ha
    have h₂:=negAntiCF hb
    rw [neg_zero] at h₁ h₂
    have h:=mul_nonneg h₁ h₂
    rw [negMulNegCF] at h
    rw [absOfNeg ha,absOfNeg hb,absOfPos h,negMulNegCF]
theorem absPowCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (a:A) (n:Nat) : rAbs (a^n)=rAbs a^n := by
  induction n with
  | zero=>rw [pow_zero,pow_zero,absOneCF]
  | succ n ih=>rw [pow_succ,pow_succ,absMulCF,ih]
theorem powAbsCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (a:A) (n:Nat) : rAbs a^n=rAbs (a^n) := (absPowCF a n).symm
private theorem powAddCF {A:Type u} [Monoid A] (a:A) (m n:Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero=>rw [Nat.add_zero,pow_zero,mul_one]
  | succ n ih=>rw [Nat.add_succ,pow_succ,ih,pow_succ,mul_assoc]
theorem evenPowAbs {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] {n:Nat} (hn:Even n) (a:A) : rAbs a^n=a^n := by
  obtain ⟨k,hk⟩:=hn
  rw [hk,powAddCF,powAddCF,←absPowCF,absMulSelfCF]
theorem powAbsTwoMul {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] {n:Nat} (a:A) : rAbs a^(2*n)=a^(2*n) :=
  evenPowAbs ⟨n,by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]⟩ a
theorem absNegOnePow {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (n:Nat) : rAbs ((-1:A)^n)=1 := by
  rw [absPowCF,absNeg,absOneCF,one_pow]
theorem absMulSelf {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (a:A) : rAbs (a*a)=a*a := by rw [absMulCF,absMulSelfCF]
theorem absSqCF {A:Type u} [Ring A] [l:LinearOrder A] [IsOrderedRing A] (x:A) : rAbs (x^2)=x^2 := by rw [pow_two,absMulSelf]
end Ordered
section Strict
local instance (priority:=4000) cleanWeakLeft {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] : PosMulMono A where
  mul_le_mul_of_nonneg_left {a} ha {b c} h := by
    obtain e|e|e:=tri a 0
    · exact False.elim (not_le_of_gt e ha)
    · subst a;rw [zero_mul,zero_mul]
    · obtain q|q|q:=tri b c
      · exact (PosMulStrictMono.mul_lt_mul_of_pos_left e q).le
      · rw [q]
      · exact False.elim (not_le_of_gt q h)
local instance (priority:=4000) cleanWeakRight {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] : MulPosMono A where
  mul_le_mul_of_nonneg_right {c} hc {a b} h := by
    obtain e|e|e:=tri c 0
    · exact False.elim (not_le_of_gt e hc)
    · subst c;rw [mul_zero,mul_zero]
    · obtain q|q|q:=tri a b
      · exact (MulPosStrictMono.mul_lt_mul_of_pos_right e q).le
      · rw [q]
      · exact False.elim (not_le_of_gt q h)
local instance (priority:=4000) cleanOrdered {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] : IsOrderedRing A where
  toIsOrderedAddMonoid := (inferInstance : IsStrictOrderedRing A).toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  toZeroLEOneClass := (inferInstance : IsStrictOrderedRing A).toZeroLEOneClass
  toPosMulMono := cleanWeakLeft
  toMulPosMono := cleanWeakRight
theorem absEqSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} : rAbs a=rAbs b↔a*a=b*b := by
  rw [←absMulSelfCF a,←absMulSelfCF b]
  exact (sqInj (absNN a) (absNN b)).symm
theorem absLtSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} : rAbs a<rAbs b↔a*a<b*b := by
  rw [←absMulSelfCF a,←absMulSelfCF b]
  exact sqLtIff (absNN a) (absNN b)
theorem absLeSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} : rAbs a≤rAbs b↔a*a≤b*b := by
  rw [←absMulSelfCF a,←absMulSelfCF b]
  exact sqLeIff (absNN a) (absNN b)
theorem absLeOneSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a:A} : rAbs a≤1↔a*a≤1 := by
  have h:=absLeSq (a:=a) (b:=(1:A))
  rwa [absOneCF,one_mul] at h
theorem sqLtCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} : a^2<b^2↔rAbs a<rAbs b := by
  rw [pow_two,pow_two]
  exact absLtSq.symm
theorem sqLeCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} : a^2≤b^2↔rAbs a≤rAbs b := by
  rw [pow_two,pow_two]
  exact absLeSq.symm
theorem absLtOfSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a^2<b^2) (hb:0≤b) : rAbs a<b := by
  have e:=sqLtCF.mp h; rwa [absOfPos hb] at e
theorem absLeOfSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a^2≤b^2) (hb:0≤b) : rAbs a≤b := by
  have e:=sqLeCF.mp h; rwa [absOfPos hb] at e
theorem leOfSq {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a^2≤b^2) (hb:0≤b) : a≤b := le_trans (leMaxL a (-a)) (absLeOfSq h hb)
theorem sqEqCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] (a b:A) : a^2=b^2↔rAbs a=rAbs b := by
  rw [pow_two,pow_two]
  exact absEqSq.symm
theorem sqLeOneCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] (a:A) : a^2≤1↔rAbs a≤1 := by
  have h:=sqLeCF (a:=a) (b:=(1:A));rwa [absOneCF,one_pow] at h
theorem sqLtOneCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] (a:A) : a^2<1↔rAbs a<1 := by
  have h:=sqLtCF (a:=a) (b:=(1:A));rwa [absOneCF,one_pow] at h
theorem oneLeSqCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] (a:A) : 1≤a^2↔1≤rAbs a := by
  have h:=sqLeCF (a:=(1:A)) (b:=a);rwa [absOneCF,one_pow] at h
theorem oneLtSqCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] (a:A) : 1<a^2↔1<rAbs a := by
  have h:=sqLtCF (a:=(1:A)) (b:=a);rwa [absOneCF,one_pow] at h
private theorem negStrictCF {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a<b) : -b< -a := by
  apply lt_of_le_not_ge (negAntiCF h.le)
  intro e
  have q:=negAntiCF e
  rw [neg_neg,neg_neg] at q
  exact not_le_of_gt h q
theorem sqLtBounds {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h1:-b<a) (h2:a<b) : a^2<b^2 := by
  apply sqLtCF.mpr
  have e: -a<b := by have h:=negStrictCF h1; rwa [neg_neg] at h
  have h:rAbs a<b := by obtain q|q:=absChoice a <;> rwa [q]
  exact lt_of_lt_of_le h (leMaxL b (-b))
theorem sqLeBounds {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h1:-b≤a) (h2:a≤b) : a^2≤b^2 := by
  apply sqLeCF.mpr
  have e: -a≤b := by have h:=negAntiCF h1; rwa [neg_neg] at h
  have h:rAbs a≤b := by obtain q|q:=absChoice a <;> rwa [q]
  exact le_trans h (leMaxL b (-b))
theorem absLtBounds {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a^2<b^2) (hb:0≤b) : -b<a∧a<b := by
  have e:=absLtOfSq h hb
  have q:=negStrictCF (lt_of_le_of_lt (leMaxR a (-a)) e)
  rw [neg_neg] at q
  exact ⟨q,lt_of_le_of_lt (leMaxL a (-a)) e⟩
theorem absLeBounds {A:Type u} [Ring A] [l:LinearOrder A] [IsStrictOrderedRing A] {a b:A} (h:a^2≤b^2) (hb:0≤b) : -b≤a∧a≤b := by
  have e:=absLeOfSq h hb
  have q:=negAntiCF (le_trans (leMaxR a (-a)) e)
  rw [neg_neg] at q
  exact ⟨q,le_trans (leMaxL a (-a)) e⟩
end Strict
section Divisibility
private theorem negDvdCF {A:Type u} [Ring A] (a b:A) : -a∣b↔a∣b := by
  constructor
  · rintro ⟨k,h⟩;refine ⟨-k,?_⟩
    calc b=(-a)*k := h
         _ = -(a*k) := neg_mul a k
         _ = a*(-k) := (mul_neg a k).symm
  · rintro ⟨k,h⟩;refine ⟨-k,?_⟩
    exact h.trans (negMulNegCF a k).symm
private theorem dvdNegCF {A:Type u} [Ring A] (a b:A) : a∣ -b↔a∣b := by
  constructor
  · rintro ⟨k,h⟩;refine ⟨-k,?_⟩
    have e:=congrArg Neg.neg h
    rw [neg_neg] at e
    exact e.trans (mul_neg a k).symm
  · rintro ⟨k,h⟩;refine ⟨-k,?_⟩
    exact (congrArg Neg.neg h).trans (mul_neg a k).symm
theorem absDvdCF {A:Type u} [Ring A] [l:LinearOrder A] (a b:A) : rAbs a∣b↔a∣b := by
  obtain e|e:=absChoice a
  · rw [e]
  · rw [e];exact negDvdCF a b
theorem absDvdSelfCF {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : rAbs a∣a :=
  (absDvdCF a a).mpr (dvd_refl a)
theorem dvdAbsCF {A:Type u} [Ring A] [l:LinearOrder A] (a b:A) : a∣rAbs b↔a∣b := by
  obtain e|e:=absChoice b
  · rw [e]
  · rw [e];exact dvdNegCF a b
theorem selfDvdAbsCF {A:Type u} [Ring A] [l:LinearOrder A] (a:A) : a∣rAbs a :=
  (dvdAbsCF a a).mpr (dvd_refl a)
theorem absDvdAbsCF {A:Type u} [Ring A] [l:LinearOrder A] (a b:A) : rAbs a∣rAbs b↔a∣b :=
  (absDvdCF a (rAbs b)).trans (dvdAbsCF a b)
end Divisibility
end Peanlib.CloudRingAbs
