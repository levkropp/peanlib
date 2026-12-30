-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.MinMax
namespace Peanlib.CloudMinMax
open Peanlib.CompareTagExact
universe u v
variable {α:Type u} {β:Type v} [LinearOrder α]
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α suppliedPartial
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α suppliedPreorder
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
private theorem leOrGt (a b:α) : a≤b ∨ b<a := by
  obtain h|h|h:=triPA a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem maxBounds (a b:α) : a≤max a b∧b≤max a b∧(∀ x, a≤x→b≤x→max a b≤x)∧(∀ x, a<x→b<x→max a b<x) := by
  obtain q|q:=leOrGt a b
  · rw [(LinearOrder.max_def a b).trans (if_pos q)]
    exact ⟨q,le_rfl,fun _ _ h=>h,fun _ _ h=>h⟩
  · rw [(LinearOrder.max_def a b).trans (if_neg (not_le_of_gt q))]
    exact ⟨le_rfl,q.le,fun _ h _=>h,fun _ h _=>h⟩
private theorem minBounds (a b:α) : min a b≤a∧min a b≤b∧(∀ x, x≤a→x≤b→x≤min a b)∧(∀ x, x<a→x<b→x<min a b) := by
  obtain q|q:=leOrGt a b
  · rw [(LinearOrder.min_def a b).trans (if_pos q)]
    exact ⟨le_rfl,q,fun _ h _=>h,fun _ h _=>h⟩
  · rw [(LinearOrder.min_def a b).trans (if_neg (not_le_of_gt q))]
    exact ⟨q.le,le_rfl,fun _ _ h=>h,fun _ _ h=>h⟩

private theorem minLeft {a b:α} (h:a≤b) : min a b=a :=
  (LinearOrder.min_def a b).trans (if_pos h)
private theorem maxRight {a b:α} (h:a≤b) : max a b=b :=
  (LinearOrder.max_def a b).trans (if_pos h)
private theorem minRight {a b:α} (h:b≤a) : min a b=b := by
  obtain q|q:=leOrGt a b
  · exact (minLeft q).trans (le_antisymm q h)
  · exact (LinearOrder.min_def a b).trans (if_neg (not_le_of_gt q))
private theorem maxLeft {a b:α} (h:b≤a) : max a b=a := by
  obtain q|q:=leOrGt a b
  · exact (maxRight q).trans (le_antisymm h q)
  · exact (LinearOrder.max_def a b).trans (if_neg (not_le_of_gt q))

theorem lowMin {a b c:α} : c≤min a b ↔ c≤a∧c≤b := by
  let m:=minBounds a b
  exact ⟨fun h=>⟨le_trans h m.1,le_trans h m.2.1⟩,fun h=>m.2.2.1 c h.1 h.2⟩
theorem highMax {a b c:α} : max a b≤c ↔ a≤c∧b≤c := by
  let m:=maxBounds a b
  exact ⟨fun h=>⟨le_trans m.1 h,le_trans m.2.1 h⟩,fun h=>m.2.2.1 c h.1 h.2⟩
theorem lowMax {a b c:α} : a≤max b c ↔ a≤b∨a≤c := by
  obtain q|q:=leOrGt b c
  · rw [maxRight q]
    exact ⟨Or.inr,fun h=>h.elim (fun w=>le_trans w q) id⟩
  · rw [maxLeft q.le]
    exact ⟨Or.inl,fun h=>h.elim id (fun w=>le_trans w q.le)⟩
theorem highMin {a b c:α} : min b c≤a ↔ b≤a∨c≤a := by
  obtain q|q:=leOrGt b c
  · rw [minLeft q]
    exact ⟨Or.inl,fun h=>h.elim id (fun w=>le_trans q w)⟩
  · rw [minRight q.le]
    exact ⟨Or.inr,fun h=>h.elim (fun w=>le_trans q.le w) id⟩
theorem strictLowMin {a b c:α} : a<min b c ↔ a<b∧a<c := by
  let m:=minBounds b c
  exact ⟨fun h=>⟨lt_of_lt_of_le h m.1,lt_of_lt_of_le h m.2.1⟩,fun h=>m.2.2.2 a h.1 h.2⟩
theorem strictHighMax {a b c:α} : max b c<a ↔ b<a∧c<a := by
  let m:=maxBounds b c
  exact ⟨fun h=>⟨lt_of_le_of_lt m.1 h,lt_of_le_of_lt m.2.1 h⟩,fun h=>m.2.2.2 a h.1 h.2⟩
theorem strictLowMax {a b c:α} : a<max b c ↔ a<b∨a<c := by
  obtain q|q:=leOrGt b c
  · rw [maxRight q]
    exact ⟨Or.inr,fun h=>h.elim (fun w=>lt_of_lt_of_le w q) id⟩
  · rw [maxLeft q.le]
    exact ⟨Or.inl,fun h=>h.elim id (fun w=>lt_of_lt_of_le w q.le)⟩
theorem strictHighMin {a b c:α} : min b c<a ↔ b<a∨c<a := by
  obtain q|q:=leOrGt b c
  · rw [minLeft q]
    exact ⟨Or.inl,fun h=>h.elim id (fun w=>lt_of_le_of_lt q w)⟩
  · rw [minRight q.le]
    exact ⟨Or.inr,fun h=>h.elim (fun w=>lt_of_le_of_lt q.le w) id⟩

theorem maxMono {a b c d:α} : a≤c→b≤d→max a b≤max c d := by
  intro ha hb
  let m:=maxBounds c d
  exact highMax.mpr ⟨le_trans ha m.1,le_trans hb m.2.1⟩
theorem minMono {a b c d:α} : c≤a→d≤b→min c d≤min a b := by
  intro ha hb
  let m:=minBounds c d
  exact lowMin.mpr ⟨le_trans m.1 ha,le_trans m.2.1 hb⟩
theorem maxMonoLeft {a b:α} (c:α) (h:a≤b) : max c a≤max c b := maxMono le_rfl h
theorem maxMonoRight {a b:α} (c:α) (h:a≤b) : max a c≤max b c := maxMono h le_rfl
theorem minMonoLeft {a b:α} (c:α) (h:b≤a) : min c b≤min c a := minMono le_rfl h
theorem minMonoRight {a b:α} (c:α) (h:b≤a) : min b c≤min a c := minMono h le_rfl
theorem boundMaxLeft {a b c:α} : a≤b→a≤max b c := fun h=>le_trans h (maxBounds b c).1
theorem boundMaxRight {a b c:α} : a≤c→a≤max b c := fun h=>le_trans h (maxBounds b c).2.1
theorem boundMinLeft {a b c:α} : b≤a→min b c≤a := fun h=>le_trans (minBounds b c).1 h
theorem boundMinRight {a b c:α} : c≤a→min b c≤a := fun h=>le_trans (minBounds b c).2.1 h
theorem strictBoundMaxLeft {a b c:α} (h:a<b) : a<max b c := lt_of_lt_of_le h (maxBounds b c).1
theorem strictBoundMaxRight {a b c:α} (h:a<c) : a<max b c := lt_of_lt_of_le h (maxBounds b c).2.1
theorem strictBoundMinLeft {a b c:α} (h:b<a) : min b c<a := lt_of_le_of_lt (minBounds b c).1 h
theorem strictBoundMinRight {a b c:α} (h:c<a) : min b c<a := lt_of_le_of_lt (minBounds b c).2.1 h

theorem minBelowMax {a b:α} : min a b≤max a b := le_trans (minBounds a b).1 (maxBounds a b).1
theorem minLeftIff {a b:α} : min a b=a↔a≤b := by
  exact ⟨fun h=>h ▸ (minBounds a b).2.1,minLeft⟩
theorem minRightIff {a b:α} : min a b=b↔b≤a := by
  exact ⟨fun h=>h ▸ (minBounds a b).1,minRight⟩
theorem maxLeftIff {a b:α} : max a b=a↔b≤a := by
  exact ⟨fun h=>h ▸ (maxBounds a b).2.1,maxLeft⟩
theorem maxRightIff {a b:α} : max a b=b↔a≤b := by
  exact ⟨fun h=>h ▸ (maxBounds a b).1,maxRight⟩
theorem minCases (a b:α) : (min a b=a∧a≤b)∨(min a b=b∧b<a) := by
  obtain q|q:=leOrGt a b
  · exact Or.inl ⟨minLeft q,q⟩
  · exact Or.inr ⟨minRight q.le,q⟩
theorem maxCases (a b:α) : (max a b=a∧b≤a)∨(max a b=b∧a<b) := by
  obtain q|q:=leOrGt b a
  · exact Or.inl ⟨maxLeft q,q⟩
  · exact Or.inr ⟨maxRight q.le,q⟩
theorem minEqCases {a b c:α} : min a b=c↔(a=c∧a≤b)∨(b=c∧b≤a) := by
  constructor
  · intro h
    obtain q|q:=minCases a b
    · exact Or.inl ⟨q.1.symm.trans h,q.2⟩
    · exact Or.inr ⟨q.1.symm.trans h,q.2.le⟩
  · intro h
    exact h.elim (fun q=>(minLeft q.2).trans q.1) (fun q=>(minRight q.2).trans q.1)
theorem maxEqCases {a b c:α} : max a b=c↔(a=c∧b≤a)∨(b=c∧a≤b) := by
  constructor
  · intro h
    obtain q|q:=maxCases a b
    · exact Or.inl ⟨q.1.symm.trans h,q.2⟩
    · exact Or.inr ⟨q.1.symm.trans h,q.2.le⟩
  · intro h
    exact h.elim (fun q=>(maxLeft q.2).trans q.1) (fun q=>(maxRight q.2).trans q.1)

theorem minMaxStrict {a b:α} : min a b<max a b↔a≠b := by
  constructor
  · intro h eq
    subst b
    rw [minLeft (a:=a) (b:=a) le_rfl,maxRight (a:=a) (b:=a) le_rfl] at h
    exact lt_irrefl _ h
  · intro h
    obtain q|q|q:=triPA a b
    · rw [minLeft q.le,maxRight q.le];exact q
    · exact False.elim (h q)
    · rw [minRight q.le,maxLeft q.le];exact q

theorem maxStrictMono {a b c d:α} (h₁:a<c) (h₂:b<d) : max a b<max c d :=
  strictHighMax.mpr ⟨lt_of_lt_of_le h₁ (maxBounds c d).1,lt_of_lt_of_le h₂ (maxBounds c d).2.1⟩
theorem minStrictMono {a b c d:α} (h₁:c<a) (h₂:d<b) : min c d<min a b :=
  strictLowMin.mpr ⟨lt_of_le_of_lt (minBounds c d).1 h₁,lt_of_le_of_lt (minBounds c d).2.1 h₂⟩

theorem choiceMin (a b:α) : min a b=a∨min a b=b := (minCases a b).elim (fun q=>Or.inl q.1) (fun q=>Or.inr q.1)
theorem choiceMax (a b:α) : max a b=a∨max a b=b := (maxCases a b).elim (fun q=>Or.inl q.1) (fun q=>Or.inr q.1)
theorem fromMaxLeft {a b c:α} (h:max a b≤c) : a≤c := le_trans (maxBounds a b).1 h
theorem fromMaxRight {a b c:α} (h:max a b≤c) : b≤c := le_trans (maxBounds a b).2.1 h
theorem fromMinLeft {a b c:α} (h:c≤min a b) : c≤a := le_trans h (minBounds a b).1
theorem fromMinRight {a b c:α} (h:c≤min a b) : c≤b := le_trans h (minBounds a b).2.1

theorem maxMinDistribL (a b c:α) : max a (min b c)=min (max a b) (max a c) := by
  obtain q|q:=leOrGt b c
  · rw [minLeft q,minLeft (maxMono le_rfl q)]
  · rw [minRight q.le,minRight (maxMono le_rfl q.le)]
theorem maxMinDistribR (a b c:α) : max (min a b) c=min (max a c) (max b c) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q,minLeft (maxMono q le_rfl)]
  · rw [minRight q.le,minRight (maxMono q.le le_rfl)]
theorem minMaxDistribL (a b c:α) : min a (max b c)=max (min a b) (min a c) := by
  obtain q|q:=leOrGt b c
  · rw [maxRight q,maxRight (minMono le_rfl q)]
  · rw [maxLeft q.le,maxLeft (minMono le_rfl q.le)]
theorem minMaxDistribR (a b c:α) : min (max a b) c=max (min a c) (min b c) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q,maxRight (minMono q le_rfl)]
  · rw [maxLeft q.le,maxLeft (minMono q.le le_rfl)]

theorem minStrictSameLeft {a b c:α} : min a c<min b c↔a<b∧a<c := by
  constructor
  · intro h
    obtain q|q:=leOrGt c a
    · rw [minRight q] at h
      exact False.elim (not_le_of_gt h (minBounds b c).2.1)
    · rw [minLeft q.le] at h
      exact ⟨lt_of_lt_of_le h (minBounds b c).1,q⟩
  · intro h
    rw [minLeft h.2.le]
    exact strictLowMin.mpr h

theorem minStrictSameRight {a b c:α} : min a b<min a c↔b<c∧b<a := by
  constructor
  · intro h
    obtain q|q:=leOrGt a b
    · rw [minLeft q] at h
      exact False.elim (not_le_of_gt h (minBounds a c).1)
    · rw [minRight q.le] at h
      exact ⟨lt_of_lt_of_le h (minBounds a c).2.1,q⟩
  · intro h
    rw [minRight h.2.le]
    exact strictLowMin.mpr ⟨h.2,h.1⟩

theorem maxStrictSameLeft {a b c:α} : max b c<max a c↔b<a∧c<a := by
  constructor
  · intro h
    obtain q|q:=leOrGt a c
    · rw [maxRight q] at h
      exact False.elim (not_le_of_gt h (maxBounds b c).2.1)
    · rw [maxLeft q.le] at h
      exact ⟨lt_of_le_of_lt (maxBounds b c).1 h,q⟩
  · intro h
    rw [maxLeft h.2.le]
    exact strictHighMax.mpr h

theorem maxStrictSameRight {a b c:α} : max a c<max a b↔c<b∧a<b := by
  constructor
  · intro h
    obtain q|q:=leOrGt b a
    · rw [maxLeft q] at h
      exact False.elim (not_le_of_gt h (maxBounds a c).1)
    · rw [maxRight q.le] at h
      exact ⟨lt_of_le_of_lt (maxBounds a c).2.1 h,q⟩
  · intro h
    rw [maxRight h.2.le]
    exact strictHighMax.mpr ⟨h.2,h.1⟩

theorem minRightComm (a b c:α) : min (min a b) c=min (min a c) b := by
  apply le_antisymm
  · apply lowMin.mpr
    exact ⟨lowMin.mpr ⟨le_trans (minBounds (min a b) c).1 (minBounds a b).1,(minBounds (min a b) c).2.1⟩,le_trans (minBounds (min a b) c).1 (minBounds a b).2.1⟩
  · apply lowMin.mpr
    exact ⟨lowMin.mpr ⟨le_trans (minBounds (min a c) b).1 (minBounds a c).1,(minBounds (min a c) b).2.1⟩,le_trans (minBounds (min a c) b).1 (minBounds a c).2.1⟩
theorem maxRightComm (a b c:α) : max (max a b) c=max (max a c) b := by
  apply le_antisymm
  · apply highMax.mpr
    exact ⟨highMax.mpr ⟨le_trans (maxBounds a c).1 (maxBounds (max a c) b).1,(maxBounds (max a c) b).2.1⟩,le_trans (maxBounds a c).2.1 (maxBounds (max a c) b).1⟩
  · apply highMax.mpr
    exact ⟨highMax.mpr ⟨le_trans (maxBounds a b).1 (maxBounds (max a b) c).1,(maxBounds (max a b) c).2.1⟩,le_trans (maxBounds a b).2.1 (maxBounds (max a b) c).1⟩

section Maps
variable [LinearOrder β]
local instance (priority := 3000) suppliedPartialB : PartialOrder β := @LinearOrder.toPartialOrder β ‹LinearOrder β›
local instance (priority := 3000) suppliedPreorderB : Preorder β := @PartialOrder.toPreorder β suppliedPartialB
local instance (priority := 3000) suppliedLEB : LE β := @Preorder.toLE β suppliedPreorderB
local instance (priority := 3000) suppliedLTB : LT β := @Preorder.toLT β suppliedPreorderB
local instance (priority := 3000) suppliedMinB : Min β := @LinearOrder.toMin β ‹LinearOrder β›
local instance (priority := 3000) suppliedMaxB : Max β := @LinearOrder.toMax β ‹LinearOrder β›


theorem monotoneMapMin {f:α→β} {a b:α} (hf:∀ {x y:α}, x≤y→f x≤f y) : f (min a b)=min (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q,minLeft (hf q)]
  · rw [minRight q.le,minRight (hf q.le)]

theorem monotoneMapMax {f:α→β} {a b:α} (hf:∀ {x y:α}, x≤y→f x≤f y) : f (max a b)=max (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q,maxRight (hf q)]
  · rw [maxLeft q.le,maxLeft (hf q.le)]

theorem antitoneMapMin {f:α→β} {a b:α} (hf:∀ {x y:α}, x≤y→f y≤f x) : f (min a b)=max (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q,maxLeft (hf q)]
  · rw [minRight q.le,maxRight (hf q.le)]

theorem antitoneMapMax {f:α→β} {a b:α} (hf:∀ {x y:α}, x≤y→f y≤f x) : f (max a b)=min (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q,minRight (hf q)]
  · rw [maxLeft q.le,minLeft (hf q.le)]

theorem monotoneOnMapMin {f:α→β} {s:α→Prop} {a b:α} (hf:∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f x≤f y) (ha:s a) (hb:s b) : f (min a b)=min (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q,minLeft (hf ha hb q)]
  · rw [minRight q.le,minRight (hf hb ha q.le)]

theorem monotoneOnMapMax {f:α→β} {s:α→Prop} {a b:α} (hf:∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f x≤f y) (ha:s a) (hb:s b) : f (max a b)=max (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q,maxRight (hf ha hb q)]
  · rw [maxLeft q.le,maxLeft (hf hb ha q.le)]

theorem antitoneOnMapMin {f:α→β} {s:α→Prop} {a b:α} (hf:∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f y≤f x) (ha:s a) (hb:s b) : f (min a b)=max (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q,maxLeft (hf ha hb q)]
  · rw [minRight q.le,maxRight (hf hb ha q.le)]

theorem antitoneOnMapMax {f:α→β} {s:α→Prop} {a b:α} (hf:∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f y≤f x) (ha:s a) (hb:s b) : f (max a b)=min (f a) (f b) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q,minRight (hf ha hb q)]
  · rw [maxLeft q.le,minLeft (hf hb ha q.le)]

end Maps
end Peanlib.CloudMinMax
