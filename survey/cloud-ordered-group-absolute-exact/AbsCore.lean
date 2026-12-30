import CompareTagExact
import Mathlib.Algebra.Order.Group.Unbundled.Abs
namespace Peanlib.CloudAbsCore
open Peanlib.CompareTagExact
universe u v
set_option linter.unusedSectionVars false
variable {A:Type u} {B:Type v} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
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
private theorem ltOrGE (a b:A) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem leOrGT (a b:A) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem minL {a b:A} (h:a≤b) : min a b=a := by rw [l.min_def,if_pos h]
private theorem minR {a b:A} (h:b≤a) : min a b=b := by
  by_cases h':a≤b
  · exact (minL h').trans (le_antisymm h' h)
  · rw [l.min_def,if_neg h']
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases h':a≤b
  · exact (maxR h').trans (le_antisymm h h')
  · rw [l.max_def,if_neg h']
private theorem mapMin (g:A→A) (h:Monotone g) (a b:A) : min (g a) (g b)=g (min a b) := by
  obtain e|e:=totalPA a b
  · rw [minL e,minL (h e)]
  · rw [minR e,minR (h e)]
private theorem mapMax (g:A→A) (h:Monotone g) (a b:A) : max (g a) (g b)=g (max a b) := by
  obtain e|e:=totalPA a b
  · rw [maxR e,maxR (h e)]
  · rw [maxL e,maxL (h e)]
private theorem minLeL (a b:A) : min a b≤a := by
  obtain e|e:=totalPA a b
  · rw [minL e]
  · rw [minR e];exact e
private theorem minLeR (a b:A) : min a b≤b := by
  obtain e|e:=totalPA a b
  · rw [minL e];exact e
  · rw [minR e]
private theorem maxLe {a b c:A} (h:a≤c) (k:b≤c) : max a b≤c := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact k
  · rw [maxL e];exact h
private theorem leMaxL (a b:A) : a≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact e
  · rw [maxL e]
private theorem leMaxR (a b:A) : b≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e]
  · rw [maxL e];exact e
private theorem chooseMax (a b:A) : max a b=a∨max a b=b := by
  obtain e|e:=totalPA a b
  · exact Or.inr (maxR e)
  · exact Or.inl (maxL e)
private theorem commMax (a b:A) : max a b=max b a := by
  obtain e|e:=totalPA a b
  · rw [maxR e,maxL e]
  · rw [maxL e,maxR e]
private theorem equalMax (a:A) : max a a=a :=
  maxR (le_refl a)

section Mul
local instance (priority:=4000) cleanInv {A:Type u} [Group A] : Inv A := (inferInstance:DivInvMonoid A).toInv
local instance (priority:=4000) cleanOne {A:Type u} [Group A] : One A := (inferInstance:MulOneClass A).toOne
local instance (priority:=3000) cleanInvOne {A:Type u} [Group A] : DivInvOneMonoid A where
  toDivInvMonoid := inferInstance
  inv_one := (mul_one ((1:A)⁻¹)).symm.trans (Group.inv_mul_cancel 1)
def mCF {A:Type u} [Group A] [l:LinearOrder A] (a:A) : A := max a a⁻¹
theorem mChoice {A:Type u} [Group A] [l:LinearOrder A] (x:A) : mCF x=x∨mCF x=x⁻¹ := chooseMax _ _
theorem leMCF {A:Type u} [Group A] [l:LinearOrder A] {a b:A} : a≤mCF b ↔ a≤b∨a≤b⁻¹ := by
  constructor
  · intro h;obtain e|e:=mChoice b
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  · intro h;exact h.elim (fun e=>le_trans e (leMaxL _ _)) (fun e=>le_trans e (leMaxR _ _))
theorem ltMCF {A:Type u} [Group A] [l:LinearOrder A] {a b:A} : a<mCF b ↔ a<b∨a<b⁻¹ := by
  constructor
  · intro h;obtain e|e:=mChoice b
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  · intro h;exact h.elim (fun e=>lt_of_lt_of_le e (leMaxL _ _)) (fun e=>lt_of_lt_of_le e (leMaxR _ _))
theorem mCases {A:Type u} [Group A] [l:LinearOrder A] {a:A} (P:A→Prop) (h1:P a) (h2:P a⁻¹) : P (mCF a) := by
  obtain e|e:=mChoice a
  · exact e.symm ▸ h1
  · exact e.symm ▸ h2
theorem eqOrInv {A:Type u} [Group A] [l:LinearOrder A] {a b:A} (h:mCF a=b) : a=b∨a=b⁻¹ := by
  obtain e|e:=mChoice a
  · exact Or.inl (e.symm.trans h)
  · have q:=congrArg Inv.inv (e.symm.trans h)
    rw [inv_inv] at q
    exact Or.inr q
private theorem mInv {A:Type u} [Group A] [l:LinearOrder A] (a:A) : mCF a⁻¹=mCF a := by
  unfold mCF
  rw [inv_inv]
  exact commMax _ _
theorem mEqM {A:Type u} [Group A] [l:LinearOrder A] {a b:A} : mCF a=mCF b ↔ a=b∨a=b⁻¹ := by
  constructor
  · intro h
    obtain p|p:=eqOrInv h
    · obtain q|q:=mChoice b
      · exact Or.inl (p.trans q)
      · exact Or.inr (p.trans q)
    · obtain q|q:=mChoice b
      · exact Or.inr (p.trans (congrArg Inv.inv q))
      · have r:=congrArg Inv.inv q
        rw [inv_inv] at r
        exact Or.inl (p.trans r)
  · intro h
    obtain p|p:=h
    · rw [p]
    · rw [p,mInv]
theorem mSquare {A:Type u} [Group A] [l:LinearOrder A] {a:A} : IsSquare (mCF a) ↔ IsSquare a := by
  apply mCases (fun b=>IsSquare b ↔ IsSquare a) (Iff.rfl)
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b⁻¹,?_⟩
    have e:=congrArg Inv.inv h
    rw [inv_inv,mul_inv_rev] at e
    exact e
  · rintro ⟨b,h⟩
    refine ⟨b⁻¹,?_⟩
    rw [h,mul_inv_rev]
theorem ltOfMCF {A:Type u} [Group A] [l:LinearOrder A] {a b:A} (h:mCF a<b) : a<b := lt_of_le_of_lt (leMaxL _ _) h
private theorem mulLeft [Mul A] [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem mulRight [Mul A] [MulRightMono A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·≤·)) a h
private theorem invGt {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:a<1) : 1<a⁻¹ := by
  obtain e|e:=ltOrGE (1:A) a⁻¹
  · exact e
  · have he:=mulLeft a e
    rw [mul_inv_cancel,mul_one] at he
    exact False.elim (not_le_of_gt h he)
private theorem invLe {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:1≤a) : a⁻¹≤1 := by
  obtain e|e:=leOrGT a⁻¹ (1:A)
  · exact e
  · have he:=mulLeft a⁻¹ h
    rw [inv_mul_cancel,mul_one] at he
    exact False.elim (not_le_of_gt e he)
private theorem oneM {A:Type u} [Group A] [l:LinearOrder A] : mCF (1:A)=1 := by
  unfold mCF
  rw [inv_one,equalMax]
theorem oneLtM {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} : 1<mCF a ↔ a≠1 := by
  constructor
  · intro h e;rw [e,oneM] at h;exact lt_irrefl _ h
  · intro h;obtain e|e|e:=tri a 1
    · exact lt_of_lt_of_le (invGt e) (leMaxR _ _)
    · exact False.elim (h e)
    · exact lt_of_lt_of_le e (leMaxL _ _)
theorem oneLtMPos {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:1<a) : 1<mCF a := (oneLtM.mpr h.ne')
theorem oneLtMNeg {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:a<1) : 1<mCF a := (oneLtM.mpr h.ne)
theorem invMLe {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] (a:A) : (mCF a)⁻¹≤a := by
  obtain e|e:=totalPA a a⁻¹
  · change (max a a⁻¹)⁻¹≤a
    rw [maxR e,inv_inv]
  · change (max a a⁻¹)⁻¹≤a
    rw [maxL e];exact e
theorem invMLeInv {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] (a:A) : (mCF a)⁻¹≤a⁻¹ := by
  have h:=invMLe a⁻¹
  rwa [mInv] at h
theorem oneLeMulM {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] (a:A) : 1≤a*mCF a := by
  have h:=mulLeft a (leMaxR a a⁻¹)
  rwa [mul_inv_cancel] at h
theorem mEqOne {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} [MulRightMono A] : mCF a=1 ↔ a=1 := by
  constructor
  · intro h
    obtain e|e|e:=tri a 1
    · exact False.elim (lt_irrefl _ (h ▸ oneLtMNeg e))
    · exact e
    · exact False.elim (lt_irrefl _ (h ▸ oneLtMPos e))
  · intro e;rw [e,oneM]
theorem mNeOne {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} [MulRightMono A] : mCF a≠1 ↔ a≠1 :=
  ⟨fun h e=>h (mEqOne.mpr e),fun h e=>h (mEqOne.mp e)⟩
theorem mLeOne {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} [MulRightMono A] : mCF a≤1 ↔ a=1 := by
  constructor
  · intro h;obtain e|e|e:=tri a 1
    · exact False.elim (not_le_of_gt (oneLtMNeg e) h)
    · exact e
    · exact False.elim (not_le_of_gt (oneLtMPos e) h)
  · intro e;rw [e,oneM]
end Mul
section Add
local instance (priority:=4000) cleanNeg {A:Type u} [AddGroup A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [AddGroup A] : Zero A := (inferInstance:AddMonoid A).toZero
local instance (priority:=3000) cleanNegZero {A:Type u} [AddGroup A] : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
def aCF {A:Type u} [AddGroup A] [l:LinearOrder A] (a:A) : A := max a (-a)
theorem aChoice {A:Type u} [AddGroup A] [l:LinearOrder A] (x:A) : aCF x=x∨aCF x=-x := chooseMax _ _
theorem leACF {A:Type u} [AddGroup A] [l:LinearOrder A] {a b:A} : a≤aCF b ↔ a≤b∨a≤-b := by
  constructor
  · intro h;obtain e|e:=aChoice b
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  · intro h;exact h.elim (fun e=>le_trans e (leMaxL _ _)) (fun e=>le_trans e (leMaxR _ _))
theorem ltACF {A:Type u} [AddGroup A] [l:LinearOrder A] {a b:A} : a<aCF b ↔ a<b∨a< -b := by
  constructor
  · intro h;obtain e|e:=aChoice b
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  · intro h;exact h.elim (fun e=>lt_of_lt_of_le e (leMaxL _ _)) (fun e=>lt_of_lt_of_le e (leMaxR _ _))
theorem aCases {A:Type u} [AddGroup A] [l:LinearOrder A] {a:A} (P:A→Prop) (h1:P a) (h2:P (-a)) : P (aCF a) := by
  obtain e|e:=aChoice a
  · exact e.symm ▸ h1
  · exact e.symm ▸ h2
theorem eqOrNeg {A:Type u} [AddGroup A] [l:LinearOrder A] {a b:A} (h:aCF a=b) : a=b∨a=-b := by
  obtain e|e:=aChoice a
  · exact Or.inl (e.symm.trans h)
  · have q:=congrArg Neg.neg (e.symm.trans h)
    rw [neg_neg] at q
    exact Or.inr q
private theorem aNeg {A:Type u} [AddGroup A] [l:LinearOrder A] (a:A) : aCF (-a)=aCF a := by
  unfold aCF
  rw [neg_neg]
  exact commMax _ _
theorem aEqA {A:Type u} [AddGroup A] [l:LinearOrder A] {a b:A} : aCF a=aCF b ↔ a=b∨a=-b := by
  constructor
  · intro h
    obtain p|p:=eqOrNeg h
    · obtain q|q:=aChoice b
      · exact Or.inl (p.trans q)
      · exact Or.inr (p.trans q)
    · obtain q|q:=aChoice b
      · exact Or.inr (p.trans (congrArg Neg.neg q))
      · have r:=congrArg Neg.neg q
        rw [neg_neg] at r
        exact Or.inl (p.trans r)
  · intro h
    obtain p|p:=h
    · rw [p]
    · rw [p,aNeg]
theorem aEven {A:Type u} [AddGroup A] [l:LinearOrder A] {a:A} : Even (aCF a) ↔ Even a := by
  apply aCases (fun b=>Even b ↔ Even a) (Iff.rfl)
  constructor
  · rintro ⟨b,h⟩
    refine ⟨-b,?_⟩
    have e:=congrArg Neg.neg h
    rw [neg_neg,neg_add_rev] at e
    exact e
  · rintro ⟨b,h⟩
    refine ⟨-b,?_⟩
    rw [h,neg_add_rev]
theorem ltOfACF {A:Type u} [AddGroup A] [l:LinearOrder A] {a b:A} (h:aCF a<b) : a<b := lt_of_le_of_lt (leMaxL _ _) h
theorem negALe {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] (a:A) : -(aCF a)≤a := by
  obtain e|e:=totalPA a (-a)
  · change -(max a (-a))≤a
    rw [maxR e,neg_neg]
  · change -(max a (-a))≤a
    rw [maxL e];exact e
theorem negALeNeg {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] (a:A) : -(aCF a)≤ -a := by
  have h:=negALe (-a)
  rwa [aNeg] at h
private theorem addLeft {A:Type u} [Add A] [LE A] [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem negGt {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} (h:a<0) : 0< -a := by
  obtain e|e:=ltOrGE (0:A) (-a)
  · exact e
  · have he:=addLeft a e
    rw [add_neg_cancel,add_zero] at he
    exact False.elim (not_le_of_gt h he)
private theorem zeroA {A:Type u} [AddGroup A] [l:LinearOrder A] : aCF (0:A)=0 := by
  unfold aCF
  rw [neg_zero,equalMax]
private theorem zeroLtA {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} : 0<aCF a ↔ a≠0 := by
  constructor
  · intro h e;rw [e,zeroA] at h;exact lt_irrefl _ h
  · intro h;obtain e|e|e:=tri a 0
    · exact lt_of_lt_of_le (negGt e) (leMaxR _ _)
    · exact False.elim (h e)
    · exact lt_of_lt_of_le e (leMaxL _ _)
theorem aEqZero {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} [AddRightMono A] : aCF a=0 ↔ a=0 := by
  constructor
  · intro h
    obtain e|e|e:=tri a 0
    · exact False.elim (lt_irrefl _ (h ▸ (zeroLtA.mpr e.ne)))
    · exact e
    · exact False.elim (lt_irrefl _ (h ▸ (zeroLtA.mpr e.ne')))
  · intro e;rw [e,zeroA]
theorem aNeZero {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} [AddRightMono A] : aCF a≠0 ↔ a≠0 :=
  ⟨fun h e=>h (aEqZero.mpr e),fun h e=>h (aEqZero.mp e)⟩
end Add
end Peanlib.CloudAbsCore
