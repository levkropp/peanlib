import RingExtra
namespace Peanlib.CloudRingSignsExt
open Peanlib.CompareTagExact Peanlib.CloudRingSign Peanlib.CloudRingExtra
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=4000) cleanNeg {A:Type u} [Ring A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [Ring A] : Zero A := (inferInstance:AddMonoid A).toZero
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
private theorem ltOrGe (a b:A) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem ltOfNotGe (a b:A)(h:¬b≤a) : a<b :=
  (ltOrGe a b).elim id (fun e=>False.elim (h e))
private theorem leOfNotGt (a b:A)(h:¬b<a) : a≤b :=
  (leOrGt a b).elim id (fun e=>False.elim (h e))
local instance (priority:=4000) cleanExists : ∀ [Ring A], ExistsAddOfLE A :=
  fun [Ring A]=> ⟨fun {a b} _=>⟨b-a,((add_comm a (b-a)).trans (sub_add_cancel b a)).symm⟩⟩
private theorem addMono [Ring A] [AddLeftMono A] (x:A) {a b:A}(h:a≤b):x+a≤x+b :=
  CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) x h
local instance (priority:=4000) strictAddCF [Ring A] [AddLeftMono A] [AddLeftReflectLE A] : AddLeftStrictMono A where
  elim x a b h := lt_iff_le_not_ge.mpr ⟨addMono x h.le,fun q=>not_le_of_gt h (AddLeftReflectLE.le_of_add_le_add_left q)⟩
local instance (priority:=4000) reflectStrictCF [Ring A] [AddLeftMono A] [AddLeftReflectLE A] : AddLeftReflectLT A where
  elim x {a b} h := lt_iff_le_not_ge.mpr ⟨AddLeftReflectLE.le_of_add_le_add_left h.le,fun q=>not_le_of_gt h (addMono x q)⟩
private theorem posNegL [Ring A] [PosMulStrictMono A] {a b:A}(ha:0<a)(hb:b<0):a*b<0 := by
  have h:=PosMulStrictMono.mul_lt_mul_of_pos_left ha hb
  rwa [mul_zero] at h
private theorem negPosR [Ring A] [MulPosStrictMono A] {a b:A}(ha:a<0)(hb:0<b):a*b<0 := by
  have h:=MulPosStrictMono.mul_lt_mul_of_pos_right hb ha
  rwa [zero_mul] at h
theorem mulNegCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftReflectLT A] [AddLeftStrictMono A] :
    a*b<0 ↔ (0<a∧b<0)∨(a<0∧0<b) := by
  constructor
  · intro h
    obtain ha|ha|ha:=tri 0 a
    · obtain hb|hb|hb:=tri 0 b
      · exact False.elim (lt_asymm h (mulPosIffCF.mpr (Or.inl ⟨ha,hb⟩)))
      · rw [←hb,mul_zero] at h;exact False.elim (lt_irrefl _ h)
      · exact Or.inl ⟨ha,hb⟩
    · rw [←ha,zero_mul] at h;exact False.elim (lt_irrefl _ h)
    · obtain hb|hb|hb:=tri 0 b
      · exact Or.inr ⟨ha,hb⟩
      · rw [←hb,mul_zero] at h;exact False.elim (lt_irrefl _ h)
      · exact False.elim (lt_asymm h (mulPosIffCF.mpr (Or.inr ⟨ha,hb⟩)))
  · intro h
    exact h.elim (fun h=>posNegL h.1 h.2) (fun h=>negPosR h.1 h.2)
theorem mulNonposCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftReflectLE A] [AddLeftMono A] :
    a*b≤0 ↔ (0≤a∧b≤0)∨(a≤0∧0≤b) := by
  constructor
  · intro h
    obtain ha|ha|ha:=tri 0 a
    · exact Or.inl ⟨ha.le,leOfNotGt _ _ (fun hb=>not_le_of_gt (mulPosIffCF.mpr (Or.inl ⟨ha,hb⟩)) h)⟩
    · obtain hb|hb:=leOrGt 0 b
      · exact Or.inr ⟨le_of_eq ha.symm,hb⟩
      · exact Or.inl ⟨le_of_eq ha,hb.le⟩
    · exact Or.inr ⟨ha.le,leOfNotGt _ _ (fun hb=>not_le_of_gt (mulPosIffCF.mpr (Or.inr ⟨ha,hb⟩)) h)⟩
  · intro h
    obtain h|h:=h
    · obtain ha|ha|ha:=tri 0 a
      · obtain hb|hb|hb:=tri 0 b
        · exact False.elim (not_le_of_gt hb h.2)
        · rw [←hb,mul_zero]
        · exact (posNegL ha hb).le
      · rw [←ha,zero_mul]
      · exact False.elim (not_le_of_gt ha h.1)
    · obtain ha|ha|ha:=tri 0 a
      · exact False.elim (not_le_of_gt ha h.1)
      · rw [←ha,zero_mul]
      · obtain hb|hb|hb:=tri 0 b
        · exact (negPosR ha hb).le
        · rw [←hb,mul_zero]
        · exact False.elim (not_le_of_gt hb h.2)
theorem nonnegNegImpCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftMono A] [AddLeftReflectLE A] :
    0≤a*b ↔ (a<0→b≤0)∧(b<0→a≤0) := by
  constructor
  · intro h
    obtain e|e:=mulNonnegIffCF.mp h
    · exact ⟨fun ha=>False.elim (not_le_of_gt ha e.1),fun hb=>False.elim (not_le_of_gt hb e.2)⟩
    · exact ⟨fun _=>e.2,fun _=>e.1⟩
  · intro h
    obtain ha|ha:=leOrGt 0 a
    · obtain hb|hb:=leOrGt 0 b
      · exact mulNonnegIffCF.mpr (Or.inl ⟨ha,hb⟩)
      · exact mulNonnegIffCF.mpr (Or.inr ⟨h.2 hb,hb.le⟩)
    · exact mulNonnegIffCF.mpr (Or.inr ⟨ha.le,h.1 ha⟩)
theorem nonposPosImpCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftMono A] [AddLeftReflectLE A] :
    a*b≤0 ↔ (0<a→b≤0)∧(b<0→0≤a) := by
  constructor
  · intro h
    obtain e|e:=mulNonposCF.mp h
    · exact ⟨fun _=>e.2,fun _=>e.1⟩
    · exact ⟨fun ha=>False.elim (not_le_of_gt ha e.1),fun hb=>False.elim (not_le_of_gt hb e.2)⟩
  · intro h
    obtain ha|ha:=ltOrGe 0 a
    · exact mulNonposCF.mpr (Or.inl ⟨ha.le,h.1 ha⟩)
    · obtain hb|hb:=leOrGt 0 b
      · exact mulNonposCF.mpr (Or.inr ⟨ha,hb⟩)
      · exact mulNonposCF.mpr (Or.inl ⟨h.2 hb,hb.le⟩)
theorem nonposNegImpCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftMono A] [AddLeftReflectLE A] :
    a*b≤0 ↔ (a<0→0≤b)∧(0<b→a≤0) := by
  constructor
  · intro h
    obtain e|e:=mulNonposCF.mp h
    · exact ⟨fun ha=>False.elim (not_le_of_gt ha e.1),fun hb=>False.elim (not_le_of_gt hb e.2)⟩
    · exact ⟨fun _=>e.2,fun _=>e.1⟩
  · intro h
    obtain ha|ha:=leOrGt 0 a
    · obtain hb|hb:=ltOrGe 0 b
      · exact mulNonposCF.mpr (Or.inr ⟨h.2 hb,hb.le⟩)
      · exact mulNonposCF.mpr (Or.inl ⟨ha,hb⟩)
    · exact mulNonposCF.mpr (Or.inr ⟨ha.le,h.1 ha⟩)
#print axioms cleanExists
#print axioms strictAddCF
#print axioms reflectStrictCF
#print axioms mulNegCF
#print axioms mulNonposCF
#print axioms nonnegNegImpCF
#print axioms nonposPosImpCF
#print axioms nonposNegImpCF
section Intervals
local instance (priority:=3000) reflectAddCF [Ring A] [AddLeftMono A] : AddLeftReflectLE A where
  le_of_add_le_add_left {a b c} h := by
    have h' : (-a)+(a+b)≤(-a)+(a+c) := addMono (-a) h
    repeat rw [←add_assoc,AddGroup.neg_add_cancel,zero_add] at h'
    exact h'
private theorem addSubCF [Ring A] (x a:A):a+(x-a)=x := (add_comm a (x-a)).trans (sub_add_cancel x a)
private theorem subNonnegCF [Ring A] [AddLeftMono A] (x a:A):0≤x-a↔a≤x := by
  constructor
  · intro h
    have e:=addMono a h
    rwa [add_zero,addSubCF] at e
  · intro h
    apply AddLeftReflectLE.le_of_add_le_add_left (a:=a)
    rwa [add_zero,addSubCF]
private theorem subNonposCF [Ring A] [AddLeftMono A] (x a:A):x-a≤0↔x≤a := by
  constructor
  · intro h
    have e:=addMono a h
    rwa [addSubCF,add_zero] at e
  · intro h
    apply AddLeftReflectLE.le_of_add_le_add_left (a:=a)
    rwa [addSubCF,add_zero]
private theorem subPosCF [Ring A] [AddLeftMono A] (x a:A):0<x-a↔a<x := by
  constructor
  · intro h
    exact lt_iff_le_not_ge.mpr ⟨(subNonnegCF x a).mp h.le,fun e=>not_le_of_gt h ((subNonposCF x a).mpr e)⟩
  · intro h
    exact lt_iff_le_not_ge.mpr ⟨(subNonnegCF x a).mpr h.le,fun e=>not_le_of_gt h ((subNonposCF x a).mp e)⟩
private theorem subNegCF [Ring A] [AddLeftMono A] (x a:A):x-a<0↔x<a := by
  constructor
  · intro h
    exact lt_iff_le_not_ge.mpr ⟨(subNonposCF x a).mp h.le,fun e=>not_le_of_gt h ((subNonnegCF x a).mpr e)⟩
  · intro h
    exact lt_iff_le_not_ge.mpr ⟨(subNonposCF x a).mpr h.le,fun e=>not_le_of_gt h ((subNonnegCF x a).mp e)⟩
theorem subMulNonnegCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftMono A] (x:A)(h:a≤b) :
    0≤(x-a)*(x-b) ↔ x≤a∨b≤x := by
  constructor
  · intro e
    obtain e|e:=mulNonnegIffCF.mp e
    · exact Or.inr ((subNonnegCF x b).mp e.2)
    · exact Or.inl ((subNonposCF x a).mp e.1)
  · intro e
    obtain e|e:=e
    · exact mulNonnegIffCF.mpr (Or.inr ⟨(subNonposCF x a).mpr e,(subNonposCF x b).mpr (e.trans h)⟩)
    · exact mulNonnegIffCF.mpr (Or.inl ⟨(subNonnegCF x a).mpr (h.trans e),(subNonnegCF x b).mpr e⟩)
theorem subMulNonposCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftMono A] (x:A)(h:a≤b) :
    (x-a)*(x-b)≤0 ↔ a≤x∧x≤b := by
  constructor
  · intro e
    obtain e|e:=mulNonposCF.mp e
    · exact ⟨(subNonnegCF x a).mp e.1,(subNonposCF x b).mp e.2⟩
    · exact ⟨h.trans ((subNonnegCF x b).mp e.2),((subNonposCF x a).mp e.1).trans h⟩
  · intro e
    exact mulNonposCF.mpr (Or.inl ⟨(subNonnegCF x a).mpr e.1,(subNonposCF x b).mpr e.2⟩)
theorem subMulPosCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftMono A] (x:A)(h:a≤b) :
    0<(x-a)*(x-b) ↔ x<a∨b<x := by
  constructor
  · intro e
    obtain e|e:=mulPosIffCF.mp e
    · exact Or.inr ((subPosCF x b).mp e.2)
    · exact Or.inl ((subNegCF x a).mp e.1)
  · intro e
    obtain e|e:=e
    · exact mulPosIffCF.mpr (Or.inr ⟨(subNegCF x a).mpr e,(subNegCF x b).mpr (lt_of_lt_of_le e h)⟩)
    · exact mulPosIffCF.mpr (Or.inl ⟨(subPosCF x a).mpr (lt_of_le_of_lt h e),(subPosCF x b).mpr e⟩)
theorem subMulNegCF {A:Type u} [Ring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftMono A] (x:A)(h:a≤b) :
    (x-a)*(x-b)<0 ↔ a<x∧x<b := by
  constructor
  · intro e
    obtain e|e:=mulNegCF.mp e
    · exact ⟨(subPosCF x a).mp e.1,(subNegCF x b).mp e.2⟩
    · exact ⟨lt_of_le_of_lt h ((subPosCF x b).mp e.2),lt_of_lt_of_le ((subNegCF x a).mp e.1) h⟩
  · intro e
    exact mulNegCF.mpr (Or.inl ⟨(subPosCF x a).mpr e.1,(subNegCF x b).mpr e.2⟩)
#print axioms reflectAddCF
#print axioms subNonnegCF
#print axioms subNonposCF
#print axioms subPosCF
#print axioms subNegCF
#print axioms subMulNonnegCF
#print axioms subMulNonposCF
#print axioms subMulPosCF
#print axioms subMulNegCF
end Intervals
end Peanlib.CloudRingSignsExt
