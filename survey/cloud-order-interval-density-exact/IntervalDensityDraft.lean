-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.Disjoint
namespace Peanlib.CloudIntervalDensity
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
private theorem ltOrGe (a b:α) : a<b ∨ b≤a := by
  obtain h|h|h:=triPA a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le


-- No choice of an element is made: the supplied density proof provides a
-- witness in Prop, and it is eliminated only into the claimed proposition.
theorem denseOpenSubset {a₁ a₂ b₁ b₂:α} [DenselyOrdered α] (hab:a₁<b₁) :
    (∀ {x:α}, (a₁<x∧x<b₁)→a₂<x∧x<b₂) ↔ a₂≤a₁∧b₁≤b₂ := by
  constructor
  · intro h
    obtain ⟨x,hxa,hxb⟩:=DenselyOrdered.dense a₁ b₁ hab
    have hx:=h ⟨hxa,hxb⟩
    constructor
    · obtain q|q:=leOrGt a₂ a₁
      · exact q
      · have a₂b₁:=lt_trans hx.1 hxb
        exact False.elim (lt_irrefl _ (h (x:=a₂) ⟨q,a₂b₁⟩).1)
    · obtain q|q:=leOrGt b₁ b₂
      · exact q
      · have a₁b₂:=lt_trans hxa hx.2
        exact False.elim (lt_irrefl _ (h (x:=b₂) ⟨a₁b₂,q⟩).2)
  · intro h x hx
    exact ⟨lt_of_le_of_lt h.1 hx.1,lt_of_lt_of_le hx.2 h.2⟩

theorem denseUpperRay {a b:α} [DenselyOrdered α] :
    (∀ {x:α}, b<x→a≤x) ↔ a≤b := by
  constructor
  · intro h
    obtain q|q:=leOrGt a b
    · exact q
    · obtain ⟨x,hbx,hxa⟩:=DenselyOrdered.dense b a q
      exact False.elim (not_le_of_gt hxa (h hbx))
  · intro h x hx
    exact le_trans h hx.le

theorem denseLowerRay {a b:α} [DenselyOrdered α] :
    (∀ {x:α}, x<b→x≤a) ↔ b≤a := by
  constructor
  · intro h
    obtain q|q:=leOrGt b a
    · exact q
    · obtain ⟨x,hax,hxb⟩:=DenselyOrdered.dense a b q
      exact False.elim (not_le_of_gt hax (h hxb))
  · intro h x hx
    exact le_trans hx.le h

theorem strictUpperRay {a b:α} :
    ((∀ {x:α}, b<x→a<x)∧¬(∀ {x:α}, a<x→b<x)) ↔ a<b := by
  constructor
  · intro h
    obtain q|q:=ltOrGe a b
    · exact q
    · exact False.elim (h.2 (fun {_} hx=>lt_of_le_of_lt q hx))
  · intro h
    exact ⟨fun {_} hx=>lt_trans h hx,fun n=>lt_irrefl _ (n (x:=b) h)⟩

theorem strictLowerRay {a b:α} :
    ((∀ {x:α}, x<b→x<a)∧¬(∀ {x:α}, x<a→x<b)) ↔ b<a := by
  constructor
  · intro h
    obtain q|q:=ltOrGe b a
    · exact q
    · exact False.elim (h.2 (fun {_} hx=>lt_of_lt_of_le hx q))
  · intro h
    exact ⟨fun {_} hx=>lt_trans hx h,fun n=>lt_irrefl _ (n (x:=b) h)⟩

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

def disCF (p q:α→Prop) : Prop := ∀ {r:α→Prop}, (∀ {x:α}, r x→p x) → (∀ {x:α}, r x→q x) → ∀ {x:α}, r x→False
private theorem disPointwise {p q:α→Prop} : disCF p q ↔ ∀ x, p x→q x→False := by
  constructor
  · intro h x hx hy
    exact h (r:=fun z=>z=x) (fun {_} ez=>ez.symm ▸ hx) (fun {_} ez=>ez.symm ▸ hy) (x:=x) rfl
  · intro h r hp hq x hx
    exact h x (hp hx) (hq hx)

theorem disjointHalfLeft {a₁ a₂ b₁ b₂:α} :
    disCF (fun x=>a₁≤x∧x<a₂) (fun x=>b₁≤x∧x<b₂) ↔ min a₂ b₂≤max a₁ b₁ := by
  let ml:=maxBounds a₁ b₁; let mu:=minBounds a₂ b₂
  constructor
  · intro h
    obtain q|q:=leOrGt (min a₂ b₂) (max a₁ b₁)
    · exact q
    · exact False.elim (disPointwise.mp h _ ⟨ml.1,lt_of_lt_of_le q mu.1⟩ ⟨ml.2.1,lt_of_lt_of_le q mu.2.1⟩)
  · intro h
    apply disPointwise.mpr
    intro x hx hy
    exact not_le_of_gt (mu.2.2.2 x hx.2 hy.2) (le_trans h (ml.2.2.1 x hx.1 hy.1))

theorem disjointHalfRight {a₁ a₂ b₁ b₂:α} :
    disCF (fun x=>a₁<x∧x≤a₂) (fun x=>b₁<x∧x≤b₂) ↔ min a₂ b₂≤max a₁ b₁ := by
  let ml:=maxBounds a₁ b₁; let mu:=minBounds a₂ b₂
  constructor
  · intro h
    obtain q|q:=leOrGt (min a₂ b₂) (max a₁ b₁)
    · exact q
    · exact False.elim (disPointwise.mp h _ ⟨lt_of_le_of_lt ml.1 q,mu.1⟩ ⟨lt_of_le_of_lt ml.2.1 q,mu.2.1⟩)
  · intro h
    apply disPointwise.mpr
    intro x hx hy
    exact not_le_of_gt (ml.2.2.2 x hx.1 hy.1) (le_trans (mu.2.2.1 x hx.2 hy.2) h)

theorem disjointDenseOpen {a₁ a₂ b₁ b₂:α} [DenselyOrdered α] :
    disCF (fun x=>a₁<x∧x<a₂) (fun x=>b₁<x∧x<b₂) ↔ min a₂ b₂≤max a₁ b₁ := by
  let ml:=maxBounds a₁ b₁; let mu:=minBounds a₂ b₂
  constructor
  · intro h
    obtain q|q:=leOrGt (min a₂ b₂) (max a₁ b₁)
    · exact q
    · obtain ⟨x,hl,hu⟩:=DenselyOrdered.dense (max a₁ b₁) (min a₂ b₂) q
      exact False.elim (disPointwise.mp h x ⟨lt_of_le_of_lt ml.1 hl,lt_of_lt_of_le hu mu.1⟩ ⟨lt_of_le_of_lt ml.2.1 hl,lt_of_lt_of_le hu mu.2.1⟩)
  · intro h
    apply disPointwise.mpr
    intro x hx hy
    exact not_le_of_gt (mu.2.2.2 x hx.2 hy.2) (le_trans h (ml.2.2.2 x hx.1 hy.1).le)

theorem disjointTouchEndpoint {x₁ x₂ y₁ y₂:α}
    (h:disCF (fun x=>x₁≤x∧x<x₂) (fun x=>y₁≤x∧x<y₂)) (hx:x₁<x₂) (h2:y₁≤x₂∧x₂<y₂) : y₁=x₂ := by
  have hm:=disjointHalfLeft.mp h
  have hmin:min x₂ y₂=x₂:=(LinearOrder.min_def x₂ y₂).trans (if_pos h2.2.le)
  rw [hmin] at hm
  obtain q|q:=leOrGt x₁ y₁
  · rw [(LinearOrder.max_def x₁ y₁).trans (if_pos q)] at hm
    exact le_antisymm h2.1 hm
  · rw [(LinearOrder.max_def x₁ y₁).trans (if_neg (not_le_of_gt q))] at hm
    exact False.elim (not_le_of_gt hx hm)
end Peanlib.CloudIntervalDensity
