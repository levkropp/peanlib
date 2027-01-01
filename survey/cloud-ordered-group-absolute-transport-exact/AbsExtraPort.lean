import AbsCore
namespace Peanlib.CloudAbsExtra
open Peanlib.CompareTagExact Peanlib.CloudAbsCore
universe u v w
set_option linter.unusedSectionVars false
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMax : Max A := l.toMax
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A):a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases h':a≤b
  · exact (maxR h').trans (le_antisymm h h')
  · rw [l.max_def,if_neg h']
private theorem mapMaxCF {A:Type u} {B:Type v} [l:LinearOrder A] [LinearOrder B] (f:A→B)(hf:Monotone f)(a b:A):
    f (max a b)=max (f a) (f b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h,maxR (hf h)]
  · rw [maxL h,maxL (hf h)]
section Mul
local instance (priority:=4000) cleanInv {A:Type u} [Group A] : Inv A := (inferInstance:DivInvMonoid A).toInv
local instance (priority:=4000) cleanOne {A:Type u} [Group A] : One A := (inferInstance:MulOneClass A).toOne
local instance (priority:=3000) cleanInvOne {A:Type u} [Group A] : DivInvOneMonoid A where
  toDivInvMonoid := inferInstance
  inv_one := (mul_one ((1:A)⁻¹)).symm.trans (Group.inv_mul_cancel 1)
theorem mapMCF {A:Type u} [Group A] [LinearOrder A] {B:Type v} {F:Type w} [Group B] [LinearOrder B] [FunLike F A B] [OrderHomClass F A B] [MonoidHomClass F A B] (f:F)(a:A):f (mCF a)=mCF (f a) := by
  unfold mCF
  rw [mapMaxCF f (OrderHomClass.mono f),map_inv]
private theorem mulLeft [Mul A] [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem mulRight [Mul A] [MulRightMono A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·≤·)) a h
private theorem invNonneg [Group A] [MulLeftMono A] {a:A}(h:a≤1):1≤a⁻¹ := by
  have q:=mulLeft a⁻¹ h
  rwa [inv_mul_cancel,mul_one] at q
private theorem absInvOfLe [Group A] [MulLeftMono A] {a:A}(h:a≤1):mCF a=a⁻¹ := by
  unfold mCF
  -- use actual total-comparison branch selection even for redundant weak order.
  obtain e|e:=totalPA a a⁻¹
  · exact maxR e
  · exact (maxL e).trans (le_antisymm (h.trans (invNonneg h)) e)
theorem mLeOfLeOneCF {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a b:A} [MulRightMono A] (ha:a≤1)(hab:b≤a):mCF a≤mCF b := by
  rw [absInvOfLe ha,absInvOfLe (hab.trans ha)]
  have p:=mulLeft a⁻¹ hab
  rw [inv_mul_cancel] at p
  have q:=mulRight b⁻¹ p
  rwa [mul_assoc,mul_inv_cancel,mul_one,one_mul] at q
#print axioms mapMCF
#print axioms mLeOfLeOneCF
end Mul
section Add
local instance (priority:=4000) cleanNeg {A:Type u} [AddGroup A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [AddGroup A] : Zero A := (inferInstance:AddMonoid A).toZero
local instance (priority:=3000) cleanNegZero {A:Type u} [AddGroup A] : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
theorem mapACF {A:Type u} [AddGroup A] [LinearOrder A] {B:Type v} {F:Type w} [AddGroup B] [LinearOrder B] [FunLike F A B] [OrderHomClass F A B] [AddMonoidHomClass F A B] (f:F)(a:A):f (aCF a)=aCF (f a) := by
  unfold aCF
  rw [mapMaxCF f (OrderHomClass.mono f),map_neg]
private theorem addLeft [Add A] [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem addRight [Add A] [AddRightMono A] (a:A) {b c:A} (h:b≤c) : b+a≤c+a := CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·≤·)) a h
private theorem negNonneg [AddGroup A] [AddLeftMono A] {a:A}(h:a≤0):0≤ -a := by
  have q:=addLeft (-a) h
  rwa [AddGroup.neg_add_cancel,add_zero] at q
private theorem absNegOfLe [AddGroup A] [AddLeftMono A] {a:A}(h:a≤0):aCF a=-a := by
  unfold aCF
  obtain e|e:=totalPA a (-a)
  · exact maxR e
  · exact (maxL e).trans (le_antisymm (h.trans (negNonneg h)) e)
theorem aLeOfNonposCF {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a b:A} [AddRightMono A] (ha:a≤0)(hab:b≤a):aCF a≤aCF b := by
  rw [absNegOfLe ha,absNegOfLe (hab.trans ha)]
  have p:=addLeft (-a) hab
  rw [AddGroup.neg_add_cancel] at p
  have q:=addRight (-b) p
  rwa [add_assoc,add_neg_cancel,add_zero,zero_add] at q
#print axioms mapACF
#print axioms aLeOfNonposCF
end Add
end Peanlib.CloudAbsExtra
