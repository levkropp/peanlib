-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.Bounds.Basic
namespace Peanlib.CloudBounds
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


def leastCF (s:α→Prop) (a:α) : Prop := s a∧∀ {x:α}, s x→a≤x
def greatestCF (s:α→Prop) (a:α) : Prop := s a∧∀ {x:α}, s x→x≤a
def upperCF (s:α→Prop) (a:α) : Prop := ∀ {x:α}, s x→x≤a
def lowerCF (s:α→Prop) (a:α) : Prop := ∀ {x:α}, s x→a≤x
def lubCF (s:α→Prop) (a:α) : Prop := leastCF (upperCF s) a
def glbCF (s:α→Prop) (a:α) : Prop := greatestCF (lowerCF s) a

theorem leastUnion {a b:α} {s t:α→Prop} (ha:leastCF s a) (hb:leastCF t b) : leastCF (fun x=>s x∨t x) (min a b) := by
  obtain q|q:=leOrGt a b
  · rw [minLeft q];exact ⟨Or.inl ha.1,fun {_} h=>h.elim (fun hx=>ha.2 hx) (fun hx=>le_trans q (hb.2 hx))⟩
  · rw [minRight q.le];exact ⟨Or.inr hb.1,fun {_} h=>h.elim (fun hx=>le_trans q.le (ha.2 hx)) (fun hx=>hb.2 hx)⟩
theorem greatestUnion {a b:α} {s t:α→Prop} (ha:greatestCF s a) (hb:greatestCF t b) : greatestCF (fun x=>s x∨t x) (max a b) := by
  obtain q|q:=leOrGt a b
  · rw [maxRight q];exact ⟨Or.inr hb.1,fun {_} h=>h.elim (fun hx=>le_trans (ha.2 hx) q) (fun hx=>hb.2 hx)⟩
  · rw [maxLeft q.le];exact ⟨Or.inl ha.1,fun {_} h=>h.elim (fun hx=>ha.2 hx) (fun hx=>le_trans (hb.2 hx) q.le)⟩
theorem lubCut {s:α→Prop} {a b:α} (ha:lubCF s a) (hb:s b) : lubCF (fun x=>s x∧b≤x) a := by
  refine ⟨fun {_} hx=>ha.1 hx.1,?_⟩
  intro c hc
  have hbc:b≤c:=hc ⟨hb,le_rfl⟩
  apply ha.2
  intro x hx
  obtain q|q:=leOrGt x b
  · exact le_trans q hbc
  · exact hc ⟨hx,q.le⟩
theorem glbCut {s:α→Prop} {a b:α} (ha:glbCF s a) (hb:s b) : glbCF (fun x=>s x∧x≤b) a := by
  refine ⟨fun {_} hx=>ha.1 hx.1,?_⟩
  intro c hc
  have hcb:c≤b:=hc ⟨hb,le_rfl⟩
  apply ha.2
  intro x hx
  obtain q|q:=leOrGt b x
  · exact le_trans hcb q
  · exact hc ⟨hx,q.le⟩
private theorem leastSingleton (a:α) : leastCF (fun x=>x=a) a := ⟨rfl,fun {_} h=>le_of_eq h.symm⟩
private theorem greatestSingleton (a:α) : greatestCF (fun x=>x=a) a := ⟨rfl,fun {_} h=>le_of_eq h⟩
theorem leastInsert (a:α) {b:α} {s:α→Prop} (hs:leastCF s b) : leastCF (fun x=>x=a∨s x) (min a b) := leastUnion (leastSingleton a) hs
theorem greatestInsert (a:α) {b:α} {s:α→Prop} (hs:greatestCF s b) : greatestCF (fun x=>x=a∨s x) (max a b) := greatestUnion (greatestSingleton a) hs
theorem leastPair {a b:α} : leastCF (fun x=>x=a∨x=b) (min a b) := leastInsert a (leastSingleton b)
theorem greatestPair {a b:α} : greatestCF (fun x=>x=a∨x=b) (max a b) := greatestInsert a (greatestSingleton b)
end Peanlib.CloudBounds
