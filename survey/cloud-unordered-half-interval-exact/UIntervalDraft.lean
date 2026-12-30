import CompareTagExact
import Mathlib.Order.Interval.Set.UnorderedInterval
namespace Peanlib.CloudUInterval
open Peanlib.CompareTagExact
universe u
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
def halfCF (a b x:A) : Prop := min a b<x ∧ x≤max a b
private theorem member (a b x:A) : halfCF a b x ↔ (a<x∧x≤b)∨(b<x∧x≤a) := by
  change (min a b < x ∧ x ≤ max a b) ↔ _
  by_cases h:a≤b
  · rw [l.min_def,if_pos h,l.max_def,if_pos h]
    exact ⟨Or.inl,fun q=>q.elim id (fun e=>False.elim (not_lt_of_ge (le_trans e.2 h) e.1))⟩
  · rw [l.min_def,if_neg h,l.max_def,if_neg h]
    have hb : b≤a := (totalPA a b).elim (fun e=>False.elim (h e)) id
    exact ⟨Or.inr,fun q=>q.elim (fun e=>False.elim (not_lt_of_ge (le_trans e.2 hb) e.1)) id⟩
private theorem contradictOrdered (a b c:A) (h:b<c)
    (H:∀x:A, ((b<x∧x≤a)∨(a<x∧x≤b)) ↔ ((c<x∧x≤a)∨(a<x∧x≤c))) : False := by
  obtain e|e|e:=tri a c
  · have q := (H c).mpr (Or.inr ⟨e,le_rfl⟩)
    exact q.elim (fun h=>not_lt_of_ge h.2 e) (fun q=>not_lt_of_ge q.2 h)
  · have q := (H c).mp (Or.inl ⟨h,le_of_eq e.symm⟩)
    exact q.elim (fun q=>lt_irrefl _ q.1) (fun q=>lt_irrefl _ (e ▸ q.1))
  · have q := (H c).mp (Or.inl ⟨h,e.le⟩)
    exact q.elim (fun q=>lt_irrefl _ q.1) (fun q=>not_lt_of_ge e.le q.1)
private theorem recover (a b c:A)
    (H:∀x:A, ((b<x∧x≤a)∨(a<x∧x≤b)) ↔ ((c<x∧x≤a)∨(a<x∧x≤c))) : b=c := by
  obtain e|e|e:=tri b c
  · exact False.elim (contradictOrdered a b c e H)
  · exact e
  · exact False.elim (contradictOrdered a c b e (fun x=>(H x).symm))
theorem injRight (a:A) : Function.Injective (fun b=>halfCF b a) := by
  intro b c h
  apply recover a b c
  intro x
  have p : (halfCF b a x)=(halfCF c a x) := congrArg (fun s:A→Prop=>s x) h
  exact (member b a x).symm.trans ((Iff.of_eq p).trans (member c a x))
theorem injLeft (a:A) : Function.Injective (halfCF a) := by
  intro b c h
  apply recover a b c
  intro x
  have p : (halfCF a b x)=(halfCF a c x) := congrArg (fun s:A→Prop=>s x) h
  exact (or_comm.trans (member a b x).symm).trans ((Iff.of_eq p).trans ((member a c x).trans or_comm))
theorem halfComm (a b:A) : halfCF a b = halfCF b a := by
  obtain h|h|h:=tri a b
  · have e : ¬b≤a := not_le_of_gt h
    unfold halfCF
    rw [l.min_def a b,l.max_def a b,l.min_def b a,l.max_def b a,if_pos h.le,if_neg e,if_pos h.le,if_neg e]
  · subst b; rfl
  · have e : ¬a≤b := not_le_of_gt h
    unfold halfCF
    rw [l.min_def a b,l.max_def a b,l.min_def b a,l.max_def b a,if_pos h.le,if_neg e,if_pos h.le,if_neg e]
end Peanlib.CloudUInterval
