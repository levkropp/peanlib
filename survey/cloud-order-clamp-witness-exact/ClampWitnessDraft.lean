-- Draft only: the actual PA arithmetic comparison-tag theorem controls
-- scalar clamping, with original LinearOrder hypotheses unchanged.
import CompareTagExact
import Mathlib.Order.Interval.Set.ProjIcc
namespace Peanlib.CloudClampWitness
open Peanlib.CompareTagExact

universe u v
variable {α : Type u} {β : Type v} [LinearOrder α]
-- Keep the supplied LinearOrder unchanged; avoid the axiom-bearing
-- higher lattice instance during elaboration of the clean source.
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α :=
  @PartialOrder.toPreorder α (@LinearOrder.toPartialOrder α ‹LinearOrder α›)
local instance (priority := 3000) suppliedLE : LE α :=
  @Preorder.toLE α (@PartialOrder.toPreorder α (@LinearOrder.toPartialOrder α ‹LinearOrder α›))
local instance (priority := 3000) suppliedLT : LT α :=
  @Preorder.toLT α (@PartialOrder.toPreorder α (@LinearOrder.toPartialOrder α ‹LinearOrder α›))
local instance (priority := 3000) suppliedMin : Min α := @LinearOrder.toMin α ‹LinearOrder α›
local instance (priority := 3000) suppliedMax : Max α := @LinearOrder.toMax α ‹LinearOrder α›
local instance (priority := 3000) suppliedOrd : Ord α := @LinearOrder.toOrd α ‹LinearOrder α›
local instance (priority := 3000) suppliedDecLE : DecidableLE α := @LinearOrder.toDecidableLE α ‹LinearOrder α›
local instance (priority := 3000) suppliedDecLT : DecidableLT α := @LinearOrder.toDecidableLT α ‹LinearOrder α›

set_option maxHeartbeats 0

private theorem triPA (x y:α) : x<y ∨ x=y ∨ y<x := by
  cases h:cmp x y with
  | lt=>exact Or.inl ((cmpLtIffCF x y).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF x y).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF x y).mp h))

private theorem maxRightCF {a b:α} (h:a≤b) : max a b=b :=
  (LinearOrder.max_def a b).trans (if_pos h)
private theorem maxLeftCF {a b:α} (h:b≤a) : max a b=a := by
  by_cases k:a≤b
  · exact (LinearOrder.max_def a b).trans ((if_pos k).trans (le_antisymm h k))
  · exact (LinearOrder.max_def a b).trans (if_neg k)
private theorem minLeftCF {a b:α} (h:a≤b) : min a b=a :=
  (LinearOrder.min_def a b).trans (if_pos h)
private theorem minRightCF {a b:α} (h:b≤a) : min a b=b := by
  by_cases k:a≤b
  · exact (LinearOrder.min_def a b).trans ((if_pos k).trans (le_antisymm k h))
  · exact (LinearOrder.min_def a b).trans (if_neg k)

private theorem lowGraph (a x:α) :
    (x≤a ∧ max a x=a) ∨ (a≤x ∧ max a x=x) := by
  obtain h|h|h:=triPA x a
  · exact Or.inl ⟨h.le,maxLeftCF h.le⟩
  · exact Or.inl ⟨le_of_eq h,maxLeftCF (le_of_eq h)⟩
  · exact Or.inr ⟨h.le,maxRightCF h.le⟩
private theorem highGraph (b x:α) :
    (b≤x ∧ min b x=b) ∨ (x≤b ∧ min b x=x) := by
  obtain h|h|h:=triPA x b
  · exact Or.inr ⟨h.le,minRightCF h.le⟩
  · exact Or.inl ⟨le_of_eq h.symm,minLeftCF (le_of_eq h.symm)⟩
  · exact Or.inl ⟨h.le,minLeftCF h.le⟩

private theorem leMaxLeftCF (a x:α) : a≤max a x := by
  obtain h|h:=lowGraph a x
  · exact h.2.symm ▸ le_rfl
  · exact h.2.symm ▸ h.1
private theorem minLeLeftCF (b x:α) : min b x≤b := by
  obtain h|h:=highGraph b x
  · exact h.2.symm ▸ le_rfl
  · exact h.2.symm ▸ h.1
private theorem maxLECF {a x b:α} (ha:a≤b) (hx:x≤b) : max a x≤b := by
  obtain h|h:=lowGraph a x
  · exact h.2.symm ▸ ha
  · exact h.2.symm ▸ hx

private theorem clampGraph (a b x:α) (h:a≤b) :
    (x≤a ∧ max a (min b x)=a) ∨
    (a≤x ∧ x≤b ∧ max a (min b x)=x) ∨
    (b≤x ∧ max a (min b x)=b) := by
  obtain hh|hh:=highGraph b x
  · exact Or.inr (Or.inr ⟨hh.1,by rw [hh.2];exact maxRightCF h⟩)
  · obtain hl|hl:=lowGraph a x
    · exact Or.inl ⟨hl.1,by rw [hh.2];exact hl.2⟩
    · exact Or.inr (Or.inl ⟨hl.1,hh.1,by rw [hh.2];exact hl.2⟩)

def projLowCF (a x:α) : {y:α // a≤y} := ⟨max a x,leMaxLeftCF _ _⟩
def projHighCF (b x:α) : {y:α // y≤b} := ⟨min b x,minLeLeftCF _ _⟩
def projClampCF (a b:α) (h:a≤b) (x:α) : {y:α // a≤y ∧ y≤b} :=
  ⟨max a (min b x),leMaxLeftCF _ _,maxLECF h (minLeLeftCF _ _)⟩
private theorem subEq {p:α→Prop} (s t:Subtype p) (h:s.val=t.val) : s=t := by
  cases s;cases t;cases h;rfl

variable {a b x:α}

theorem lowOfLE (hx:x≤a) : projLowCF a x=⟨a,le_rfl⟩ := by
  apply subEq
  obtain h|h:=lowGraph a x
  · exact h.2
  · exact h.2.trans (le_antisymm hx h.1)

theorem highOfLE (hx:b≤x) : projHighCF b x=⟨b,le_rfl⟩ := by
  apply subEq
  obtain h|h:=highGraph b x
  · exact h.2
  · exact h.2.trans (le_antisymm h.1 hx)

theorem clampOfLELeft (h:a≤b) {x:α} (hx:x≤a) : projClampCF a b h x=⟨a,le_rfl,h⟩ := by
  apply subEq
  obtain h₁|h₂|h₃:=clampGraph a b x h
  · exact h₁.2
  · exact h₂.2.2.trans (le_antisymm hx h₂.1)
  · exact h₃.2.trans (le_antisymm (le_trans h₃.1 hx) h)

theorem clampOfRightLE (h:a≤b) {x:α} (hx:b≤x) : projClampCF a b h x=⟨b,h,le_rfl⟩ := by
  apply subEq
  obtain h₁|h₂|h₃:=clampGraph a b x h
  · exact h₁.2.trans (le_antisymm h (le_trans hx h₁.1))
  · exact h₂.2.2.trans (le_antisymm h₂.2.1 hx)
  · exact h₃.2

theorem lowSelf (a:α) : projLowCF a a=⟨a,le_rfl⟩ := lowOfLE le_rfl
theorem highSelf (b:α) : projHighCF b b=⟨b,le_rfl⟩ := highOfLE le_rfl
theorem clampLeft (h:a≤b) : projClampCF a b h a=⟨a,le_rfl,h⟩ := clampOfLELeft h le_rfl
theorem clampRight (h:a≤b) : projClampCF a b h b=⟨b,h,le_rfl⟩ := clampOfRightLE h le_rfl

theorem lowEqSelf : projLowCF a x=⟨a,le_rfl⟩ ↔ x≤a := by
  constructor
  · intro he
    obtain h|h:=lowGraph a x
    · exact h.1
    · have e:= congrArg Subtype.val he
      exact le_of_eq (h.2.symm.trans e)
  · exact lowOfLE

theorem highEqSelf : projHighCF b x=⟨b,le_rfl⟩ ↔ b≤x := by
  constructor
  · intro he
    obtain h|h:=highGraph b x
    · exact h.1
    · have e:=congrArg Subtype.val he
      exact le_of_eq (e.symm.trans h.2)
  · exact highOfLE

theorem clampEqLeft (h:a<b) :
    projClampCF a b h.le x=⟨a,le_rfl,h.le⟩ ↔ x≤a := by
  constructor
  · intro he
    have e:=congrArg Subtype.val he
    obtain h₁|h₂|h₃:=clampGraph a b x h.le
    · exact h₁.1
    · exact le_of_eq (h₂.2.2.symm.trans e)
    · exact False.elim (ne_of_lt h (e.symm.trans h₃.2))
  · exact clampOfLELeft h.le

theorem clampEqRight (h:a<b) :
    projClampCF a b h.le x=⟨b,h.le,le_rfl⟩ ↔ b≤x := by
  constructor
  · intro he
    have e:=congrArg Subtype.val he
    obtain h₁|h₂|h₃:=clampGraph a b x h.le
    · exact False.elim (ne_of_lt h (h₁.2.symm.trans e))
    · exact le_of_eq (e.symm.trans h₂.2.2)
    · exact h₃.1
  · exact clampOfRightLE h.le

theorem lowOfMem (h:a≤x) : projLowCF a x=⟨x,h⟩ := by
  apply subEq
  obtain h₁|h₂:=lowGraph a x
  · exact h₁.2.trans (le_antisymm h h₁.1)
  · exact h₂.2

theorem highOfMem (h:x≤b) : projHighCF b x=⟨x,h⟩ := by
  apply subEq
  obtain h₁|h₂:=highGraph b x
  · exact h₁.2.trans (le_antisymm h₁.1 h)
  · exact h₂.2

theorem clampOfMem (h:a≤b) {x:α} (hx:a≤x∧x≤b) : projClampCF a b h x=⟨x,hx⟩ := by
  apply subEq
  obtain h₁|h₂|h₃:=clampGraph a b x h
  · exact h₁.2.trans (le_antisymm hx.1 h₁.1)
  · exact h₂.2.2
  · exact h₃.2.trans (le_antisymm h₃.1 hx.2)

theorem lowCoe (x:{y:α // a≤y}) : projLowCF a x=x := by cases x;exact lowOfMem _
theorem highCoe (x:{y:α // y≤b}) : projHighCF b x=x := by cases x;exact highOfMem _
theorem clampVal (h:a≤b) (x:{y:α // a≤y∧y≤b}) : projClampCF a b h x=x := by cases x;exact clampOfMem _ _
theorem lowSurjective : Function.Surjective (projLowCF a) := fun x=>⟨x,lowCoe x⟩
theorem highSurjective : Function.Surjective (projHighCF b) := fun x=>⟨x,highCoe x⟩
theorem clampSurjective (h:a≤b) : Function.Surjective (projClampCF a b h) := fun x=>⟨x,clampVal h x⟩
theorem lowExtendLE (f:{y:α // a≤y}→β) (h:x≤a) : f (projLowCF a x)=f ⟨a,le_rfl⟩ := congrArg f (lowOfLE h)
theorem highExtendLE (f:{y:α // y≤b}→β) (h:b≤x) : f (projHighCF b x)=f ⟨b,le_rfl⟩ := congrArg f (highOfLE h)
theorem clampExtendLeft (h:a≤b) {x:α} (f:{y:α // a≤y∧y≤b}→β) (hx:x≤a) :
    f (projClampCF a b h x)=f ⟨a,le_rfl,h⟩ := congrArg f (clampOfLELeft h hx)
theorem clampExtendRight (h:a≤b) {x:α} (f:{y:α // a≤y∧y≤b}→β) (hx:b≤x) :
    f (projClampCF a b h x)=f ⟨b,h,le_rfl⟩ := congrArg f (clampOfRightLE h hx)
theorem lowExtendMem (f:{y:α // a≤y}→β) (h:a≤x) : f (projLowCF a x)=f ⟨x,h⟩ := congrArg f (lowOfMem h)
theorem highExtendMem (f:{y:α // y≤b}→β) (h:x≤b) : f (projHighCF b x)=f ⟨x,h⟩ := congrArg f (highOfMem h)
theorem clampExtendMem (h:a≤b) {x:α} (f:{y:α // a≤y∧y≤b}→β) (hx:a≤x∧x≤b) :
    f (projClampCF a b h x)=f ⟨x,hx⟩ := congrArg f (clampOfMem h hx)
end Peanlib.CloudClampWitness



