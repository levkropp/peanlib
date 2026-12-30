-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Minimal
namespace Peanlib.CloudImageMinimal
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

def minimalCF (P:α→Prop) (x:α) : Prop := P x∧∀ {y:α}, P y→y≤x→x≤y
def maximalCF (P:α→Prop) (x:α) : Prop := P x∧∀ {y:α}, P y→x≤y→y≤x
def leastCF (P:α→Prop) (x:α) : Prop := P x∧∀ {y:α}, P y→x≤y
def greatestCF (P:α→Prop) (x:α) : Prop := P x∧∀ {y:α}, P y→y≤x
theorem minimalLe {P:α→Prop} {x y:α} (h:minimalCF P x) (hy:P y) : x≤y := by
  obtain q|q:=leOrGt x y
  · exact q
  · exact h.2 hy q.le
theorem maximalGe {P:α→Prop} {x y:α} (h:maximalCF P x) (hy:P y) : y≤x := by
  obtain q|q:=leOrGt y x
  · exact q
  · exact h.2 hy q.le
theorem minimalIffLeast {s:α→Prop} {a:α} : minimalCF s a↔leastCF s a :=
  ⟨fun h=>⟨h.1,fun {_} hy=>minimalLe h hy⟩,fun h=>⟨h.1,fun {_} hy _=>h.2 hy⟩⟩
theorem maximalIffGreatest {s:α→Prop} {a:α} : maximalCF s a↔greatestCF s a :=
  ⟨fun h=>⟨h.1,fun {_} hy=>maximalGe h hy⟩,fun h=>⟨h.1,fun {_} hy _=>h.2 hy⟩⟩

universe w
variable {ι:Type w}
def minimalForCF (Q:ι→Prop) (f:ι→α) (i:ι) : Prop := Q i∧∀ {j:ι}, Q j→f j≤f i→f i≤f j
def maximalForCF (Q:ι→Prop) (f:ι→α) (i:ι) : Prop := Q i∧∀ {j:ι}, Q j→f i≤f j→f j≤f i
theorem minimalForLe {i j:ι} {Q:ι→Prop} {f:ι→α} (h:minimalForCF Q f i) (hj:Q j) : f i≤f j := by
  obtain q|q:=leOrGt (f i) (f j)
  · exact q
  · exact h.2 hj q.le
theorem maximalForGe {i j:ι} {Q:ι→Prop} {f:ι→α} (h:maximalForCF Q f i) (hj:Q j) : f j≤f i := by
  obtain q|q:=leOrGt (f j) (f i)
  · exact q
  · exact h.2 hj q.le

def upperCF (s:α→Prop) (a:α) : Prop := ∀ {x:α}, s x→x≤a
def lowerCF (s:α→Prop) (a:α) : Prop := ∀ {x:α}, s x→a≤x
def lubCF (s:α→Prop) (a:α) : Prop := leastCF (upperCF s) a
def glbCF (s:α→Prop) (a:α) : Prop := greatestCF (lowerCF s) a
theorem denseLubOpen [DenselyOrdered α] {a:α} : lubCF (fun x=>x<a) a := by
  refine ⟨fun {_} h=>h.le,?_⟩
  intro b h
  obtain q|q:=leOrGt a b
  · exact q
  · obtain ⟨x,hbx,hxa⟩:=DenselyOrdered.dense b a q
    exact False.elim (not_le_of_gt hbx (h hxa))
theorem denseGlbOpen [DenselyOrdered α] {a:α} : glbCF (fun x=>a<x) a := by
  refine ⟨fun {_} h=>h.le,?_⟩
  intro b h
  obtain q|q:=leOrGt b a
  · exact q
  · obtain ⟨x,hax,hxb⟩:=DenselyOrdered.dense a b q
    exact False.elim (not_le_of_gt hxb (h hax))

section Image
variable [Preorder β]
local instance (priority := 3000) suppliedLEB : LE β := @Preorder.toLE β ‹Preorder β›
local instance (priority := 3000) suppliedLTB : LT β := @Preorder.toLT β ‹Preorder β›
def upperB (s:β→Prop) (a:β) : Prop := ∀ {x:β}, s x→x≤a
def lowerB (s:β→Prop) (a:β) : Prop := ∀ {x:β}, s x→a≤x
def leastB (s:β→Prop) (a:β) : Prop := s a∧lowerB s a
def greatestB (s:β→Prop) (a:β) : Prop := s a∧upperB s a
def imageCF (f:α→β) (s:α→Prop) (y:β) : Prop := ∃ x, s x∧f x=y
private theorem monoReflect {f:α→β} (hf:∀ {x y:α},x<y→f x<f y) (x y:α) : f x≤f y↔x≤y := by
  constructor
  · intro h
    obtain q|q:=leOrGt x y
    · exact q
    · exact False.elim (not_le_of_gt (hf q) h)
  · intro h
    obtain q|q|q:=triPA x y
    · exact (hf q).le
    · exact le_of_eq (congrArg f q)
    · exact False.elim (not_le_of_gt q h)
private theorem antiReflect {f:α→β} (hf:∀ {x y:α},x<y→f y<f x) (x y:α) : f x≤f y↔y≤x := by
  constructor
  · intro h
    obtain q|q:=leOrGt y x
    · exact q
    · exact False.elim (not_le_of_gt (hf q) h)
  · intro h
    obtain q|q|q:=triPA y x
    · exact (hf q).le
    · exact le_of_eq (congrArg f q.symm)
    · exact False.elim (not_le_of_gt q h)
private theorem monoInject {f:α→β} (hf:∀ {x y:α},x<y→f x<f y) {x y:α} (h:f x=f y) : x=y :=
  le_antisymm ((monoReflect hf x y).mp (le_of_eq h)) ((monoReflect hf y x).mp (le_of_eq h.symm))
private theorem antiInject {f:α→β} (hf:∀ {x y:α},x<y→f y<f x) {x y:α} (h:f x=f y) : x=y :=
  le_antisymm ((antiReflect hf y x).mp (le_of_eq h.symm)) ((antiReflect hf x y).mp (le_of_eq h))
theorem monoUpperImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f x<f y) : upperB (imageCF f s) (f a) ↔ upperCF s a := by
  constructor
  · intro h x hx
    exact (monoReflect hf x a).mp (h ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=hy
    exact (monoReflect hf x a).mpr (h hx)
theorem monoLowerImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f x<f y) : lowerB (imageCF f s) (f a) ↔ lowerCF s a := by
  constructor
  · intro h x hx
    exact (monoReflect hf a x).mp (h ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=hy
    exact (monoReflect hf a x).mpr (h hx)
theorem antiUpperImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f y<f x) : upperB (imageCF f s) (f a) ↔ lowerCF s a := by
  constructor
  · intro h x hx
    exact (antiReflect hf x a).mp (h ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=hy
    exact (antiReflect hf x a).mpr (h hx)
theorem antiLowerImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f y<f x) : lowerB (imageCF f s) (f a) ↔ upperCF s a := by
  constructor
  · intro h x hx
    exact (antiReflect hf a x).mp (h ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=hy
    exact (antiReflect hf a x).mpr (h hx)
theorem monoLeastImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f x<f y) : leastB (imageCF f s) (f a) ↔ leastCF s a := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=h.1
    exact ⟨monoInject hf he ▸ hx,(monoLowerImage hf).mp h.2⟩
  · intro h
    exact ⟨⟨a,h.1,rfl⟩,(monoLowerImage hf).mpr h.2⟩
theorem monoGreatestImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f x<f y) : greatestB (imageCF f s) (f a) ↔ greatestCF s a := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=h.1
    exact ⟨monoInject hf he ▸ hx,(monoUpperImage hf).mp h.2⟩
  · intro h
    exact ⟨⟨a,h.1,rfl⟩,(monoUpperImage hf).mpr h.2⟩
theorem antiLeastImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f y<f x) : leastB (imageCF f s) (f a) ↔ greatestCF s a := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=h.1
    exact ⟨antiInject hf he ▸ hx,(antiLowerImage hf).mp h.2⟩
  · intro h
    exact ⟨⟨a,h.1,rfl⟩,(antiLowerImage hf).mpr h.2⟩
theorem antiGreatestImage {f:α→β} {a:α} {s:α→Prop} (hf:∀ {x y:α},x<y→f y<f x) : greatestB (imageCF f s) (f a) ↔ leastCF s a := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=h.1
    exact ⟨antiInject hf he ▸ hx,(antiUpperImage hf).mp h.2⟩
  · intro h
    exact ⟨⟨a,h.1,rfl⟩,(antiUpperImage hf).mpr h.2⟩
end Image
end Peanlib.CloudImageMinimal

-- Match the native source declaration's binder order exactly. The explicit
-- field projection keeps the wrappers free of the nominal lattice instance.
namespace Peanlib.CloudImageMinimal
universe u v
def directLE (α:Type u) (lo:LinearOrder α) : LE α :=
  @Preorder.toLE α (@PartialOrder.toPreorder α (@LinearOrder.toPartialOrder α lo))
theorem minimalLeExact {α:Type u} {P:α→Prop} {x y:α} [lo:LinearOrder α]
    (h:@minimalCF α lo P x) (hy:P y) : @LE.le α (directLE α lo) x y :=
  @minimalLe α lo P x y h hy
theorem maximalLeExact {α:Type u} {P:α→Prop} {x y:α} [lo:LinearOrder α]
    (h:@maximalCF α lo P x) (hy:P y) : @LE.le α (directLE α lo) y x :=
  @maximalGe α lo P x y h hy
theorem minimalForLeExact {ι:Type u} {α:Type v} [lo:LinearOrder α] {i j:ι} {Q:ι→Prop} {f:ι→α}
    (h:@minimalForCF α lo ι Q f i) (hj:Q j) : @LE.le α (directLE α lo) (f i) (f j) :=
  @minimalForLe α lo ι i j Q f h hj
theorem maximalForLeExact {ι:Type u} {α:Type v} [lo:LinearOrder α] {i j:ι} {Q:ι→Prop} {f:ι→α}
    (h:@maximalForCF α lo ι Q f i) (hj:Q j) : @LE.le α (directLE α lo) (f j) (f i) :=
  @maximalForGe α lo ι i j Q f h hj
end Peanlib.CloudImageMinimal
