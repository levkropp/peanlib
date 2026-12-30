import UnorderedIntervalDraft
namespace Peanlib.CloudUnorderedOpen
open Peanlib.CloudUnorderedInterval Peanlib.CompareTagExact
universe u
variable {α:Type u} [LinearOrder α]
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
private theorem orient (a b:α) :
    (a≤b ∧ min a b=a ∧ max a b=b) ∨ (b≤a ∧ min a b=b ∧ max a b=a) := by
  obtain h|h:=leOrGt a b
  · exact Or.inl ⟨h,(LinearOrder.min_def a b).trans (if_pos h),(LinearOrder.max_def a b).trans (if_pos h)⟩
  · have n : ¬a≤b := not_le_of_gt h
    exact Or.inr ⟨h.le,(LinearOrder.min_def a b).trans (if_neg n),(LinearOrder.max_def a b).trans (if_neg n)⟩

def openCF (a b x:α) : Prop := min a b<x ∧ x<max a b
private theorem memOpen {a b x:α} : openCF a b x ↔ (a<x∧x<b)∨(b<x∧x<a) := by
  unfold openCF
  obtain h|h:=orient a b
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inl,fun k=>k.elim id (fun q=>False.elim (not_le_of_gt (lt_trans q.1 q.2) h.1))⟩
  · rw [h.2.1,h.2.2]
    exact ⟨Or.inr,fun k=>k.elim (fun q=>False.elim (not_le_of_gt (lt_trans q.1 q.2) h.1)) id⟩

variable {a b c x : α}

theorem triangleClosedExact : ∀ x,closedCF a c x→closedCF a b x ∨ closedCF b c x := by
  intro x hx
  obtain h|h:=leOrGt x b
  · obtain q|q:=memClosedExact.mp hx
    · exact Or.inl (memClosedExact.mpr (Or.inl ⟨q.1,h⟩))
    · exact Or.inr (memClosedExact.mpr (Or.inr ⟨q.1,h⟩))
  · obtain q|q:=memClosedExact.mp hx
    · exact Or.inr (memClosedExact.mpr (Or.inl ⟨h.le,q.2⟩))
    · exact Or.inl (memClosedExact.mpr (Or.inr ⟨h.le,q.2⟩))

theorem iocSubsetHalfExact : ∀ x,a<x∧x≤b→halfCF a b x :=
  fun _ h=>memHalfExact.mpr (Or.inl h)
theorem iocSubsetHalfReverseExact : ∀ x,a<x∧x≤b→halfCF b a x :=
  fun _ h=>memHalfExact.mpr (Or.inr h)
theorem eqOfMemHalfReverseExact : halfCF a c b→halfCF a b c→b=c := by
  intro hb hc
  have h₁ : halfCF c a b := memHalfExact.mpr ((memHalfExact.mp hb).elim Or.inr Or.inl)
  have h₂ : halfCF b a c := memHalfExact.mpr ((memHalfExact.mp hc).elim Or.inr Or.inl)
  exact eqOfMemHalfExact h₁ h₂

theorem leftNotMemOpenExact : ¬openCF a b a := by
  intro h;exact (memOpen.mp h).elim (fun q=>lt_irrefl _ q.1) (fun q=>lt_irrefl _ q.2)
theorem rightNotMemOpenExact : ¬openCF a b b := by
  intro h;exact (memOpen.mp h).elim (fun q=>lt_irrefl _ q.2) (fun q=>lt_irrefl _ q.1)
theorem iooSubsetOpenExact : ∀ x,a<x∧x<b→ openCF a b x := fun _ h=>memOpen.mpr (Or.inl h)
theorem iooSubsetOpenReverseExact : ∀ x,b<x∧x<a→ openCF a b x := fun _ h=>memOpen.mpr (Or.inr h)
theorem memOpenLTExact (ha:a<x) (hb:x<b) : openCF a b x := memOpen.mpr (Or.inl ⟨ha,hb⟩)
theorem memOpenGTExact (hb:b<x) (ha:x<a) : openCF a b x := memOpen.mpr (Or.inr ⟨hb,ha⟩)

theorem openSubsetClosedExact : ∀ x,openCF a b x→closedCF a b x := by
  intro x h
  apply memClosedExact.mpr
  exact (memOpen.mp h).elim (fun q=>Or.inl ⟨q.1.le,q.2.le⟩) (fun q=>Or.inr ⟨q.1.le,q.2.le⟩)

theorem openSubsetIooExact {a₁ a₂ b₁ b₂:α} (ha:a₂≤a₁∧a₁≤b₂) (hb:a₂≤b₁∧b₁≤b₂) :
    ∀ x,openCF a₁ b₁ x→a₂<x∧x<b₂ := by
  intro x q
  obtain q|q:=memOpen.mp q
  · exact ⟨lt_of_le_of_lt ha.1 q.1,lt_of_lt_of_le q.2 hb.2⟩
  · exact ⟨lt_of_le_of_lt hb.1 q.1,lt_of_lt_of_le q.2 ha.2⟩

theorem nonemptyHalfExact : (∃ x,halfCF a b x)↔a≠b := by
  constructor
  · intro ⟨x,h⟩ e;cases e;exact halfEqualEmpty _ _ h
  · intro ne
    obtain h|h|h:=triPA a b
    · exact ⟨b,rightMemHalfExact.mpr h⟩
    · exact False.elim (ne h)
    · exact ⟨a,leftMemHalfExact.mpr h⟩

theorem nonemptyOpenExact [DenselyOrdered α] : (∃ x,openCF a b x)↔a≠b := by
  constructor
  · intro ⟨x,h⟩ e;cases e;exact (memOpen.mp h).elim (fun q=>lt_asymm q.1 q.2) (fun q=>lt_asymm q.1 q.2)
  · intro ne
    obtain h|h|h:=triPA a b
    · obtain ⟨x,hx,hb⟩:=exists_between h;exact ⟨x,memOpenLTExact hx hb⟩
    · exact False.elim (ne h)
    · obtain ⟨x,hx,hb⟩:=exists_between h;exact ⟨x,memOpenGTExact hx hb⟩
end Peanlib.CloudUnorderedOpen
