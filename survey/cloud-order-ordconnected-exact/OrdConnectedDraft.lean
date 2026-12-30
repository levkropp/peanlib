-- Source-only draft: the original supplied linear order and genuine PA
-- comparison-tag classifier select the two endpoint orientations.
import UnorderedIntervalOpenDraft
import Mathlib.Order.Interval.Set.OrdConnected
namespace Peanlib.CloudOrdConnected
open Peanlib.CompareTagExact Peanlib.CloudUnorderedInterval Peanlib.CloudUnorderedOpen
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
private theorem closedSwap {a b x:α} (h:closedCF a b x) : closedCF b a x :=
  memClosedExact.mpr ((memClosedExact.mp h).elim Or.inr Or.inl)
private theorem uIccContainsIcc {a b x:α} (h:a≤x∧x≤b) : closedCF a b x := memClosedExact.mpr (Or.inl h)

theorem closedConnected {a b:α} : Set.OrdConnected (fun x=>closedCF a b x) := by
  constructor
  intro x hx y hy z hz
  obtain h|h:=leOrGt a b
  · have hl:a≤x:=(memClosedExact.mp hx).elim And.left (fun q=>le_trans h q.1)
    have hr:y≤b:=(memClosedExact.mp hy).elim And.right (fun q=>le_trans q.2 h)
    exact memClosedExact.mpr (Or.inl ⟨le_trans hl hz.1,le_trans hz.2 hr⟩)
  · have hl:b≤x:=(memClosedExact.mp hx).elim (fun q=>le_trans h.le q.1) And.left
    have hr:y≤a:=(memClosedExact.mp hy).elim (fun q=>le_trans q.2 h.le) And.right
    exact memClosedExact.mpr (Or.inr ⟨le_trans hl hz.1,le_trans hz.2 hr⟩)
theorem halfConnected {a b:α} : Set.OrdConnected (fun x=>halfCF a b x) := by
  constructor
  intro x hx y hy z hz
  obtain h|h:=leOrGt a b
  · have hl:a<x:=(memHalfExact.mp hx).elim And.left (fun q=>lt_of_le_of_lt h q.1)
    have hr:y≤b:=(memHalfExact.mp hy).elim And.right (fun q=>le_trans q.2 h)
    exact memHalfExact.mpr (Or.inl ⟨lt_of_lt_of_le hl hz.1,le_trans hz.2 hr⟩)
  · have hl:b<x:=(memHalfExact.mp hx).elim (fun q=>lt_of_le_of_lt h.le q.1) And.left
    have hr:y≤a:=(memHalfExact.mp hy).elim (fun q=>le_trans q.2 h.le) And.right
    exact memHalfExact.mpr (Or.inr ⟨lt_of_lt_of_le hl hz.1,le_trans hz.2 hr⟩)

theorem connectedClosedSubset {s:α→Prop} (hs:Set.OrdConnected s) {x:α} (hx:s x) {y:α} (hy:s y) :
    ∀ {z:α}, closedCF x y z→s z := by
  intro z hz
  obtain h|h:=memClosedExact.mp hz
  · exact hs.out' hx hy h
  · exact hs.out' hy hx h

theorem connectedHalfSubset {s:α→Prop} (hs:Set.OrdConnected s) {x:α} (hx:s x) {y:α} (hy:s y) :
    ∀ {z:α}, halfCF x y z→s z := by
  intro z hz
  exact connectedClosedSubset hs hx hy (halfSubsetClosedExact z hz)

theorem connectedIff {s:α→Prop} : Set.OrdConnected s ↔ (∀ {x:α}, s x→∀ {y:α}, s y→∀ {z:α}, closedCF x y z→s z) := by
  constructor
  · intro h;exact fun {_} hx {_} hy {_} hz=>connectedClosedSubset h hx hy hz
  · intro h;exact ⟨fun {_} hx {_} hy {_} hz=>h hx hy (uIccContainsIcc hz)⟩

theorem connectedAnchor {s:α→Prop} {x:α} (h:∀ y:α,s y→∀ {z:α},closedCF x y z→s z) : Set.OrdConnected s := by
  apply connectedIff.mpr
  intro a ha b hb z hz
  obtain q|q:=triangleClosedExact (a:=a) (b:=x) (c:=b) z hz
  · exact h a ha (closedSwap q)
  · exact h b hb q

theorem connectedAnchorLeftIff {s:α→Prop} {x:α} (hx:s x) :
    Set.OrdConnected s ↔ (∀ {y:α},s y→∀ {z:α},closedCF x y z→s z) := by
  exact ⟨fun hs=>fun {_} hy {_} hz=>connectedClosedSubset hs hx hy hz,fun h=>connectedAnchor (fun _ hy {_} hz=>h hy hz)⟩
theorem connectedAnchorRightIff {s:α→Prop} {x:α} (hx:s x) :
    Set.OrdConnected s ↔ (∀ {y:α},s y→∀ {z:α},closedCF y x z→s z) := by
  exact ⟨fun hs=>fun {_} hy {_} hz=>connectedClosedSubset hs hy hx hz,fun h=>connectedAnchor (fun _ hy {_} hz=>h hy (closedSwap hz))⟩
end Peanlib.CloudOrdConnected
