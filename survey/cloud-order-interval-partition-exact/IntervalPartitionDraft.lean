-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.Interval.Set.LinearOrder
namespace Peanlib.CloudIntervalPartition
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


theorem part_Ioi_subset_Ioo_union_Ici {a b:α} : ∀ {x:α}, a<x → (a<x∧x<b)∨b≤x := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

theorem part_Ici_subset_Ico_union_Ici {a b:α} : ∀ {x:α}, a≤x → (a≤x∧x<b)∨b≤x := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

theorem part_Ioi_subset_Ioc_union_Ioi {a b:α} : ∀ {x:α}, a<x → (a<x∧x≤b)∨b<x := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

theorem part_Ici_subset_Icc_union_Ioi {a b:α} : ∀ {x:α}, a≤x → (a≤x∧x≤b)∨b<x := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

theorem part_Ioi_subset_Ioc_union_Ici {a b:α} : ∀ {x:α}, a<x → (a<x∧x≤b)∨b≤x := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h.le

theorem part_Ici_subset_Icc_union_Ici {a b:α} : ∀ {x:α}, a≤x → (a≤x∧x≤b)∨b≤x := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h.le

theorem part_Iic_subset_Iio_union_Icc {a b:α} : ∀ {x:α}, x≤b → x<a∨(a≤x∧x≤b) := by
  intro x hx
  obtain h|h:=ltOrGe x a
  · exact Or.inl h
  · exact Or.inr ⟨h,hx⟩

theorem part_Iio_subset_Iio_union_Ico {a b:α} : ∀ {x:α}, x<b → x<a∨(a≤x∧x<b) := by
  intro x hx
  obtain h|h:=ltOrGe x a
  · exact Or.inl h
  · exact Or.inr ⟨h,hx⟩

theorem part_Iic_subset_Iic_union_Ioc {a b:α} : ∀ {x:α}, x≤b → x≤a∨(a<x∧x≤b) := by
  intro x hx
  obtain h|h:=leOrGt x a
  · exact Or.inl h
  · exact Or.inr ⟨h,hx⟩

theorem part_Iio_subset_Iic_union_Ioo {a b:α} : ∀ {x:α}, x<b → x≤a∨(a<x∧x<b) := by
  intro x hx
  obtain h|h:=leOrGt x a
  · exact Or.inl h
  · exact Or.inr ⟨h,hx⟩

theorem part_Iic_subset_Iic_union_Icc {a b:α} : ∀ {x:α}, x≤b → x≤a∨(a≤x∧x≤b) := by
  intro x hx
  obtain h|h:=leOrGt x a
  · exact Or.inl h
  · exact Or.inr ⟨h.le,hx⟩

theorem part_Iio_subset_Iic_union_Ico {a b:α} : ∀ {x:α}, x<b → x≤a∨(a≤x∧x<b) := by
  intro x hx
  obtain h|h:=leOrGt x a
  · exact Or.inl h
  · exact Or.inr ⟨h.le,hx⟩

theorem part_Ioo_subset_Ioo_union_Ico {a b c:α} : ∀ {x:α}, (a<x∧x<c) → (a<x∧x<b)∨(b≤x∧x<c) := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ico_subset_Ico_union_Ico {a b c:α} : ∀ {x:α}, (a≤x∧x<c) → (a≤x∧x<b)∨(b≤x∧x<c) := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Icc_subset_Ico_union_Icc {a b c:α} : ∀ {x:α}, (a≤x∧x≤c) → (a≤x∧x<b)∨(b≤x∧x≤c) := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ioc_subset_Ioo_union_Icc {a b c:α} : ∀ {x:α}, (a<x∧x≤c) → (a<x∧x<b)∨(b≤x∧x≤c) := by
  intro x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ioo_subset_Ioc_union_Ioo {a b c:α} : ∀ {x:α}, (a<x∧x<c) → (a<x∧x≤b)∨(b<x∧x<c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ico_subset_Icc_union_Ioo {a b c:α} : ∀ {x:α}, (a≤x∧x<c) → (a≤x∧x≤b)∨(b<x∧x<c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Icc_subset_Icc_union_Ioc {a b c:α} : ∀ {x:α}, (a≤x∧x≤c) → (a≤x∧x≤b)∨(b<x∧x≤c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ioc_subset_Ioc_union_Ioc {a b c:α} : ∀ {x:α}, (a<x∧x≤c) → (a<x∧x≤b)∨(b<x∧x≤c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem part_Ioo_subset_Ioc_union_Ico {a b c:α} : ∀ {x:α}, (a<x∧x<c) → (a<x∧x≤b)∨(b≤x∧x<c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h.le,hx.2⟩

theorem part_Ico_subset_Icc_union_Ico {a b c:α} : ∀ {x:α}, (a≤x∧x<c) → (a≤x∧x≤b)∨(b≤x∧x<c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h.le,hx.2⟩

theorem part_Icc_subset_Icc_union_Icc {a b c:α} : ∀ {x:α}, (a≤x∧x≤c) → (a≤x∧x≤b)∨(b≤x∧x≤c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h.le,hx.2⟩

theorem part_Ioc_subset_Ioc_union_Icc {a b c:α} : ∀ {x:α}, (a<x∧x≤c) → (a<x∧x≤b)∨(b≤x∧x≤c) := by
  intro x hx
  obtain h|h:=leOrGt x b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h.le,hx.2⟩

theorem part_notMem_Ici {a c:α} : (¬a≤c) ↔ c<a := by
  constructor
  · intro hn
    obtain h|h:=leOrGt a c
    · exact False.elim (hn h)
    · exact h
  · intro h
    exact not_le_of_gt h

theorem part_notMem_Iic {a c:α} : (¬c≤a) ↔ a<c := by
  constructor
  · intro hn
    obtain h|h:=leOrGt c a
    · exact False.elim (hn h)
    · exact h
  · intro h
    exact not_le_of_gt h

theorem part_notMem_Ioi {a c:α} : (¬a<c) ↔ c≤a := by
  constructor
  · intro hn
    obtain h|h:=ltOrGe a c
    · exact False.elim (hn h)
    · exact h
  · intro h
    exact not_lt_of_ge h

theorem part_notMem_Iio {a c:α} : (¬c<a) ↔ a≤c := by
  constructor
  · intro hn
    obtain h|h:=ltOrGe c a
    · exact False.elim (hn h)
    · exact h
  · intro h
    exact not_lt_of_ge h

theorem part_Ico_subset_Ico_iff {a₁ a₂ b₁ b₂:α} : a₁<b₁ → ((∀ {x:α}, (a₁≤x∧x<b₁)→a₂≤x∧x<b₂) ↔ a₂≤a₁∧b₁≤b₂) := by
  intro hab
  constructor
  · intro h
    have ha:=h (x:=a₁) ⟨le_rfl,hab⟩
    refine ⟨ha.1,?_⟩
    obtain q|q:=leOrGt b₁ b₂
    · exact q
    · exact False.elim (lt_irrefl _ (h (x:=b₂) ⟨ha.2.le,q⟩).2)
  · intro h x hx
    exact ⟨le_trans h.1 hx.1,lt_of_lt_of_le hx.2 h.2⟩

theorem part_Ioc_subset_Ioc_iff {a₁ a₂ b₁ b₂:α} : a₁<b₁ → ((∀ {x:α}, (a₁<x∧x≤b₁)→a₂<x∧x≤b₂) ↔ b₁≤b₂∧a₂≤a₁) := by
  intro hab
  constructor
  · intro h
    have hb:=h (x:=b₁) ⟨hab,le_rfl⟩
    refine ⟨hb.2,?_⟩
    obtain q|q:=leOrGt a₂ a₁
    · exact q
    · exact False.elim (lt_irrefl _ (h (x:=a₂) ⟨q,hb.1.le⟩).1)
  · intro h x hx
    exact ⟨lt_of_le_of_lt h.2 hx.1,le_trans hx.2 h.1⟩

theorem part_Ioi_subset_Ioi_iff {a b:α} : (∀ {x:α}, b<x→a<x) ↔ a≤b := by
  constructor
  · intro h
    obtain q|q:=leOrGt a b
    · exact q
    · exact False.elim (lt_irrefl _ (h (x:=a) q))
  · intro h x hx
    exact lt_of_le_of_lt h hx

theorem part_Iio_subset_Iio_iff {a b:α} : (∀ {x:α}, x<b→x<a) ↔ b≤a := by
  constructor
  · intro h
    obtain q|q:=leOrGt b a
    · exact q
    · exact False.elim (lt_irrefl _ (h (x:=a) q))
  · intro h x hx
    exact lt_of_lt_of_le hx h

theorem part_Ioo_subset_Ioo_union_Ioo {a a₁ b b₁ c d:α} : a≤a₁ → c<b → b₁≤d → ∀ {x:α}, (a₁<x∧x<b₁) → (a<x∧x<b)∨(c<x∧x<d) := by
  intro h₁ h₂ h₃ x hx
  obtain h|h:=ltOrGe x b
  · exact Or.inl ⟨lt_of_le_of_lt h₁ hx.1,h⟩
  · exact Or.inr ⟨lt_of_lt_of_le h₂ h,lt_of_lt_of_le hx.2 h₃⟩

end Peanlib.CloudIntervalPartition
