-- Source-only draft: the original supplied linear order and genuine PA
-- comparison-tag classifier select the two endpoint orientations.
import CompareTagExact
import Mathlib.Order.Interval.Set.UnorderedInterval
namespace Peanlib.CloudUnorderedInterval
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
private theorem maxRight {a b:α} (h:a≤b) : max a b=b :=
  (LinearOrder.max_def a b).trans (if_pos h)
private theorem minLeft {a b:α} (h:a≤b) : min a b=a :=
  (LinearOrder.min_def a b).trans (if_pos h)
private theorem orient (a b:α) :
    (a≤b ∧ min a b=a ∧ max a b=b) ∨ (b≤a ∧ min a b=b ∧ max a b=a) := by
  obtain h|h:=leOrGt a b
  · exact Or.inl ⟨h,minLeft h,maxRight h⟩
  · have n : ¬a≤b := not_le_of_gt h
    exact Or.inr ⟨h.le,(LinearOrder.min_def a b).trans (if_neg n),(LinearOrder.max_def a b).trans (if_neg n)⟩

def closedCF (a b x:α) : Prop := min a b≤x ∧ x≤max a b
def halfCF (a b x:α) : Prop := min a b<x ∧ x≤max a b

theorem memClosedExact {a b c:α} : closedCF b c a ↔ (b≤a∧a≤c)∨(c≤a∧a≤b) := by
  unfold closedCF
  obtain h|h:=orient b c
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inl,fun k=>k.elim id (fun q=>⟨le_trans h.1 q.1,le_trans q.2 h.1⟩)⟩
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inr,fun k=>k.elim (fun q=>⟨le_trans h.1 q.1,le_trans q.2 h.1⟩) id⟩

theorem notMemClosedLTExact {a b c:α} (ha:c<a) (hb:c<b) : ¬closedCF a b c := by
  intro h
  obtain h|h:=memClosedExact.mp h
  · exact not_le_of_gt ha h.1
  · exact not_le_of_gt hb h.1

theorem notMemClosedGTExact {a b c:α} (ha:a<c) (hb:b<c) : ¬closedCF a b c := by
  intro h
  obtain h|h:=memClosedExact.mp h
  · exact not_le_of_gt hb h.2
  · exact not_le_of_gt ha h.2

theorem memHalfExact {a b c:α} : halfCF b c a ↔ (b<a∧a≤c)∨(c<a∧a≤b) := by
  unfold halfCF
  obtain h|h:=orient b c
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inl,fun k=>k.elim id (fun q=>False.elim (not_le_of_gt q.1 (le_trans q.2 h.1)))⟩
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inr,fun k=>k.elim (fun q=>False.elim (not_le_of_gt q.1 (le_trans q.2 h.1))) id⟩

theorem notMemHalfExact {a b c:α} : ¬halfCF b c a ↔ (a≤b∧a≤c)∨(c<a∧b<a) := by
  constructor
  · intro no
    obtain hp|hp:=orient b c
    · obtain h|h:=leOrGt a b
      · exact Or.inl ⟨h,le_trans h hp.1⟩
      · obtain k|k:=leOrGt a c
        · exact False.elim (no (memHalfExact.mpr (Or.inl ⟨h,k⟩)))
        · exact Or.inr ⟨k,h⟩
    · obtain h|h:=leOrGt a c
      · exact Or.inl ⟨le_trans h hp.1,h⟩
      · obtain k|k:=leOrGt a b
        · exact False.elim (no (memHalfExact.mpr (Or.inr ⟨h,k⟩)))
        · exact Or.inr ⟨h,k⟩
  · intro h k
    obtain k|k:=memHalfExact.mp k
    · exact h.elim (fun q=>not_le_of_gt k.1 q.1) (fun q=>not_le_of_gt q.1 k.2)
    · exact h.elim (fun q=>not_le_of_gt k.1 q.2) (fun q=>not_le_of_gt q.2 k.2)

theorem leftMemHalfExact {a b:α} : halfCF a b a ↔ b<a := by
  constructor
  · intro h;exact (memHalfExact.mp h).elim (fun q=>False.elim (lt_irrefl _ q.1)) And.left
  · intro h;exact memHalfExact.mpr (Or.inr ⟨h,le_rfl⟩)
theorem rightMemHalfExact {a b:α} : halfCF a b b ↔ a<b := by
  constructor
  · intro h;exact (memHalfExact.mp h).elim And.left (fun q=>False.elim (lt_irrefl _ q.1))
  · intro h;exact memHalfExact.mpr (Or.inl ⟨h,le_rfl⟩)

theorem forallHalfExact {a b:α} {P:α→Prop} :
    (∀ x,halfCF a b x→P x) ↔ (∀ x,a<x∧x≤b→P x) ∧ ∀ x,b<x∧x≤a→P x := by
  constructor
  · intro h;exact ⟨fun x q=>h x (memHalfExact.mpr (Or.inl q)),fun x q=>h x (memHalfExact.mpr (Or.inr q))⟩
  · intro h x q;exact (memHalfExact.mp q).elim (h.1 x) (h.2 x)

private theorem closedLeft (a b:α) : closedCF a b a := by
  obtain h|h:=orient a b
  · exact memClosedExact.mpr (Or.inl ⟨le_rfl,h.1⟩)
  · exact memClosedExact.mpr (Or.inr ⟨h.1,le_rfl⟩)
private theorem closedRight (a b:α) : closedCF a b b := by
  obtain h|h:=orient a b
  · exact memClosedExact.mpr (Or.inl ⟨h.1,le_rfl⟩)
  · exact memClosedExact.mpr (Or.inr ⟨le_rfl,h.1⟩)

theorem closedSubsetIffExact {a₁ a₂ b₁ b₂:α} :
    (∀ x,closedCF a₁ b₁ x→closedCF a₂ b₂ x) ↔
      min a₂ b₂≤min a₁ b₁ ∧ max a₁ b₁≤max a₂ b₂ := by
  constructor
  · intro h
    obtain q|q:=orient a₁ b₁
    · exact ⟨q.2.1.symm ▸ (h a₁ (closedLeft a₁ b₁)).1,q.2.2.symm ▸ (h b₁ (closedRight a₁ b₁)).2⟩
    · exact ⟨q.2.1.symm ▸ (h b₁ (closedRight a₁ b₁)).1,q.2.2.symm ▸ (h a₁ (closedLeft a₁ b₁)).2⟩
  · intro h x k;exact ⟨le_trans h.1 k.1,le_trans k.2 h.2⟩

theorem halfSubsetOfClosedExact {a b c d:α}
    (h:∀ x,closedCF a b x→closedCF c d x) :
    ∀ x,halfCF a b x→halfCF c d x := by
  have q:=closedSubsetIffExact.mp h
  intro x k
  exact ⟨lt_of_le_of_lt q.1 k.1,le_trans k.2 q.2⟩
theorem halfSubsetClosedExact {a b:α} : ∀ x,halfCF a b x→closedCF a b x :=
  fun x h=>memClosedExact.mpr ((memHalfExact.mp h).elim (fun q=>Or.inl ⟨q.1.le,q.2⟩) (fun q=>Or.inr ⟨q.1.le,q.2⟩))

theorem eqOfMemHalfExact {a b c:α} : halfCF b c a→halfCF a c b→a=b := by
  intro ha hb
  obtain ha|ha:=memHalfExact.mp ha <;> obtain hb|hb:=memHalfExact.mp hb
  · exact False.elim (lt_asymm ha.1 hb.1)
  · exact False.elim (not_le_of_gt hb.1 (le_trans hb.2 ha.2))
  · exact False.elim (not_le_of_gt ha.1 (le_trans ha.2 hb.2))
  · exact le_antisymm ha.2 hb.2

theorem eqOfNotMemHalfExact {a b c:α} (ha:a≤c) (hb:b≤c) :
    ¬halfCF b c a→¬halfCF a c b→a=b := by
  intro h k
  exact le_antisymm ((notMemHalfExact.mp h).elim And.left (fun q=>False.elim (not_le_of_gt q.1 ha)))
    ((notMemHalfExact.mp k).elim And.left (fun q=>False.elim (not_le_of_gt q.1 hb)))

section LatticeTarget
variable [Lattice β]
def latticeClosed (a b x:β) : Prop := a⊓b≤x ∧ x≤a⊔b

theorem monotoneOnMapsExact {f:α→β} {a b:α}
    (hf:MonotoneOn f (fun x=>closedCF a b x)) :
    ∀ ⦃x⦄,closedCF a b x→latticeClosed (f a) (f b) (f x) := by
  intro x h
  have ha:=closedLeft a b
  have hb:=closedRight a b
  obtain q|q:=memClosedExact.mp h
  · exact ⟨le_trans inf_le_left (hf ha h q.1),le_trans (hf h hb q.2) le_sup_right⟩
  · exact ⟨le_trans inf_le_right (hf hb h q.1),le_trans (hf h ha q.2) le_sup_left⟩

theorem antitoneOnMapsExact {f:α→β} {a b:α}
    (hf:AntitoneOn f (fun x=>closedCF a b x)) :
    ∀ ⦃x⦄,closedCF a b x→latticeClosed (f a) (f b) (f x) := by
  intro x h
  have ha:=closedLeft a b
  have hb:=closedRight a b
  obtain q|q:=memClosedExact.mp h
  · exact ⟨le_trans inf_le_right (hf h hb q.2),le_trans (hf ha h q.1) le_sup_left⟩
  · exact ⟨le_trans inf_le_left (hf h ha q.2),le_trans (hf hb h q.1) le_sup_right⟩

theorem monotoneMapsExact {f:α→β} {a b:α} (hf:Monotone f) :
    ∀ ⦃x⦄,closedCF a b x→latticeClosed (f a) (f b) (f x) :=
  monotoneOnMapsExact (by intro x hx y hy h; exact hf h)
theorem antitoneMapsExact {f:α→β} {a b:α} (hf:Antitone f) :
    ∀ ⦃x⦄,closedCF a b x→latticeClosed (f a) (f b) (f x) :=
  antitoneOnMapsExact (by intro x hx y hy h; exact hf h)
theorem monotoneOnImageExact {f:α→β} {a b:α}
    (hf:MonotoneOn f (fun x=>closedCF a b x)) :
    ∀ y:β,(∃ x,closedCF a b x ∧ f x=y)→latticeClosed (f a) (f b) y := by
  intro y ⟨x,h,e⟩;exact e ▸ monotoneOnMapsExact hf h
theorem antitoneOnImageExact {f:α→β} {a b:α}
    (hf:AntitoneOn f (fun x=>closedCF a b x)) :
    ∀ y:β,(∃ x,closedCF a b x ∧ f x=y)→latticeClosed (f a) (f b) y := by
  intro y ⟨x,h,e⟩;exact e ▸ antitoneOnMapsExact hf h
theorem monotoneImageExact {f:α→β} {a b:α} (hf:Monotone f) :
    ∀ y:β,(∃ x,closedCF a b x ∧ f x=y)→latticeClosed (f a) (f b) y :=
  monotoneOnImageExact (by intro x hx y hy h; exact hf h)
theorem antitoneImageExact {f:α→β} {a b:α} (hf:Antitone f) :
    ∀ y:β,(∃ x,closedCF a b x ∧ f x=y)→latticeClosed (f a) (f b) y :=
  antitoneOnImageExact (by intro x hx y hy h; exact hf h)
end LatticeTarget

-- Standalone boundary fixtures; not source coverage.
theorem closedEqualEndpoint (a:α) : closedCF a a a := closedLeft a a
theorem halfEqualEmpty (a x:α) : ¬halfCF a a x := by
  intro h
  exact (memHalfExact.mp h).elim (fun q=>not_le_of_gt q.1 q.2) (fun q=>not_le_of_gt q.1 q.2)
end Peanlib.CloudUnorderedInterval
