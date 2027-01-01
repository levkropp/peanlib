import RingSignsExt
namespace Peanlib.CloudRingSquaresExt
open Peanlib.CompareTagExact
universe u
set_option linter.unusedSectionVars false
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem leOrGt (a b:A) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem addMono [Semiring A] [AddLeftMono A] (x:A) {a b:A}(h:a≤b):x+a≤x+b :=
  CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) x h
private theorem squarePos [Semiring A] [PosMulMono A] {a:A}(h:0≤a):0≤a*a := by
  have q:=PosMulMono.mul_le_mul_of_nonneg_left h h
  rwa [mul_zero] at q
private theorem sqVal [Semiring A] (a:A):a^2=a*a := by rw [pow_succ,pow_one]
theorem mulSelfNonnegCF {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulMono A] [AddLeftMono A] (a:A):0≤a*a := by
  obtain ha|ha:=leOrGt 0 a
  · exact squarePos ha
  · obtain ⟨b,hb⟩:=exists_add_of_le ha.le
    have hb0:0≤b := by
      obtain e|e:=leOrGt 0 b
      · exact e
      · have q:=addMono a e.le
        rw [←hb,add_zero] at q
        exact False.elim (not_le_of_gt ha q)
    have hbb:=squarePos hb0
    have eq : b*b=a*a := by
      calc
        b*b=b*b+a*(a+b) := by rw [←hb,mul_zero,add_zero]
        _=a*a+(a+b)*b := by rw [mul_add,add_mul,add_left_comm,add_comm (b*b) (a*b)]
        _=a*a := by rw [←hb,zero_mul,add_zero]
    exact eq ▸ hbb
theorem sqNonnegCF {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulMono A] [AddLeftMono A] (a:A):0≤a^2 := by
  rw [sqVal];exact mulSelfNonnegCF a
private theorem squareZero [Semiring A] [NoZeroDivisors A] (a:A) (h:a*a=0):a=0 :=
  (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h).elim id id
theorem sqNonposIffCF {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulMono A] [AddLeftMono A] [NoZeroDivisors A] (a:A):a^2≤0↔a=0 := by
  constructor
  · intro h
    exact squareZero a ((sqVal a).symm.trans (le_antisymm h (sqNonnegCF a)))
  · intro h
    subst a
    rw [sqVal,zero_mul]
theorem sqSumZeroCF {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [NoZeroDivisors A] [ExistsAddOfLE A] [PosMulMono A] [AddLeftMono A] :
    a*a+b*b=0↔a=0∧b=0 := by
  constructor
  · intro h
    have ea:=mulSelfNonnegCF a
    have eb:=mulSelfNonnegCF b
    have ha:=addMono (a*a) eb
    have hb:=addMono (b*b) ea
    rw [add_zero,h] at ha
    rw [add_zero,add_comm (b*b) (a*a),h] at hb
    exact ⟨squareZero a (le_antisymm ha ea),squareZero b (le_antisymm hb eb)⟩
  · rintro ⟨rfl,rfl⟩
    rw [zero_mul,add_zero]
theorem eqZeroSqSumCF {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [NoZeroDivisors A] [ExistsAddOfLE A] [PosMulMono A] [AddLeftMono A] (h:a*a+b*b=0):a=0 :=
  (sqSumZeroCF.mp h).1
#print axioms mulSelfNonnegCF
#print axioms sqNonnegCF
#print axioms sqNonposIffCF
#print axioms sqSumZeroCF
#print axioms eqZeroSqSumCF
section OrderedRing
local instance (priority:=4000) cleanNeg {A:Type u} [Ring A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [Ring A] : Zero A := (inferInstance:AddMonoid A).toZero
local instance (priority:=3000) cleanNegZero {A:Type u} [Ring A] : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
private theorem onePosCF [Ring A] [ZeroLEOneClass A] [NeZero (1:A)] : 0<(1:A) := by
  obtain h|h|h:=tri (0:A) 1
  · exact h
  · exact False.elim (NeZero.ne 1 h.symm)
  · exact False.elim (not_le_of_gt h ZeroLEOneClass.zero_le_one)
private theorem addStrict [Ring A] [AddLeftStrictMono A] (x:A) {a b:A}(h:a<b):x+a<x+b :=
  CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) x h
theorem negOneLtZeroCF {A:Type u} [Ring A] [l:LinearOrder A] [ZeroLEOneClass A] [NeZero (1:A)] [AddLeftStrictMono A] : -(1:A)<0 := by
  have h:=addStrict (-(1:A)) (onePosCF (A:=A))
  rwa [add_zero,AddGroup.neg_add_cancel] at h
theorem subOneLtCF {A:Type u} [Ring A] [l:LinearOrder A] [ZeroLEOneClass A] [NeZero (1:A)] [AddLeftStrictMono A] (a:A):a-1<a := by
  have h:=addStrict a (negOneLtZeroCF (A:=A))
  rwa [←sub_eq_add_neg,add_zero] at h
private theorem weakSq [Ring A] [MulPosMono A] [PosMulMono A] {a b:A}(ha:0≤a)(h:a≤b):a*a≤b*b :=
  (PosMulMono.mul_le_mul_of_nonneg_left ha h).trans (MulPosMono.mul_le_mul_of_nonneg_right (ha.trans h) h)
private theorem negMulNegCF [Ring A] (a b:A):(-a)*(-b)=a*b := by
  rw [neg_mul,mul_neg,neg_neg]
theorem selfSqLeNegBoundsCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosMono A] [PosMulMono A] [AddLeftMono A] (h₁:a≤b)(h₂:-a≤b):a*a≤b*b := by
  obtain h|h:=leOrGt 0 a
  · exact weakSq h h₁
  · have h0:=addMono (-a) h.le
    rw [AddGroup.neg_add_cancel,add_zero] at h0
    rw [←negMulNegCF a a]
    exact weakSq h0 h₂
#print axioms negOneLtZeroCF
#print axioms subOneLtCF
#print axioms selfSqLeNegBoundsCF
end OrderedRing
end Peanlib.CloudRingSquaresExt
