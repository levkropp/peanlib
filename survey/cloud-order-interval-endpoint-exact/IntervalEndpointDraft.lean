import IntervalPartitionDraft
import Mathlib.Order.Interval.Set.LinearOrder
namespace Peanlib.CloudIntervalEndpoint
open Peanlib.CloudIntervalPartition
universe u
variable {α:Type u} [LinearOrder α]
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α suppliedPartial
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α suppliedPreorder
set_option maxHeartbeats 0

theorem upperRayInjective : ∀ {a b:α}, (fun x:α=>a<x)=(fun x:α=>b<x) → a=b := by
  intro a b h
  have ab : a≤b := (part_Ioi_subset_Ioi_iff (a:=a) (b:=b)).mp (fun {x} hx=>Eq.mp (congrFun h.symm x) hx)
  have ba : b≤a := (part_Ioi_subset_Ioi_iff (a:=b) (b:=a)).mp (fun {x} hx=>Eq.mp (congrFun h x) hx)
  exact le_antisymm ab ba

theorem lowerRayInjective : ∀ {a b:α}, (fun x:α=>x<a)=(fun x:α=>x<b) → a=b := by
  intro a b h
  have ab : a≤b := (part_Iio_subset_Iio_iff (a:=b) (b:=a)).mp (fun {x} hx=>Eq.mp (congrFun h x) hx)
  have ba : b≤a := (part_Iio_subset_Iio_iff (a:=a) (b:=b)).mp (fun {x} hx=>Eq.mp (congrFun h.symm x) hx)
  exact le_antisymm ab ba

theorem upperRayIff {a b:α} : (fun x:α=>a<x)=(fun x:α=>b<x) ↔ a=b :=
  ⟨upperRayInjective,fun h=>h ▸ rfl⟩

theorem lowerRayIff {a b:α} : (fun x:α=>x<a)=(fun x:α=>x<b) ↔ a=b :=
  ⟨lowerRayInjective,fun h=>h ▸ rfl⟩

private theorem eqIcoEndpoints {a b c d:α} (h:a<b ∨ c<d)
    (e : (fun x:α=>a≤x∧x<b)=(fun x:α=>c≤x∧x<d)) : a=c∧b=d := by
  have ac : ∀ {x:α}, (a≤x∧x<b) → c≤x∧x<d := fun {x} hx=>Eq.mp (congrFun e x) hx
  have ca : ∀ {x:α}, (c≤x∧x<d) → a≤x∧x<b := fun {x} hx=>Eq.mp (congrFun e.symm x) hx
  have ab : a<b := by
    cases h with
    | inl h=>exact h
    | inr h=>have w:=ca (x:=c) ⟨le_rfl,h⟩;exact lt_of_le_of_lt w.1 w.2
  have cd : c<d := by
    have w:=ac (x:=a) ⟨le_rfl,ab⟩
    exact lt_of_le_of_lt w.1 w.2
  have p: c≤a∧b≤d := (part_Ico_subset_Ico_iff ab).mp ac
  have q: a≤c∧d≤b := (part_Ico_subset_Ico_iff cd).mp ca
  exact ⟨le_antisymm q.1 p.1,le_antisymm p.2 q.2⟩

theorem icoEquality {a b c d:α} (h:a<b ∨ c<d) :
    (fun x:α=>a≤x∧x<b)=(fun x:α=>c≤x∧x<d) ↔ a=c∧b=d :=
  ⟨eqIcoEndpoints h,fun ⟨rfl,rfl⟩=>rfl⟩

private theorem eqIocEndpoints {a b c d:α} (h:a<b ∨ c<d)
    (e : (fun x:α=>a<x∧x≤b)=(fun x:α=>c<x∧x≤d)) : a=c∧b=d := by
  have ac : ∀ {x:α}, (a<x∧x≤b) → c<x∧x≤d := fun {x} hx=>Eq.mp (congrFun e x) hx
  have ca : ∀ {x:α}, (c<x∧x≤d) → a<x∧x≤b := fun {x} hx=>Eq.mp (congrFun e.symm x) hx
  have ab : a<b := by
    cases h with
    | inl h=>exact h
    | inr h=>have w:=ca (x:=d) ⟨h,le_rfl⟩;exact lt_of_lt_of_le w.1 w.2
  have cd : c<d := by
    have w:=ac (x:=b) ⟨ab,le_rfl⟩
    exact lt_of_lt_of_le w.1 w.2
  have p: b≤d∧c≤a := (part_Ioc_subset_Ioc_iff ab).mp ac
  have q: d≤b∧a≤c := (part_Ioc_subset_Ioc_iff cd).mp ca
  exact ⟨le_antisymm q.2 p.2,le_antisymm p.1 q.1⟩

theorem iocEquality {a b c d:α} (h:a<b ∨ c<d) :
    (fun x:α=>a<x∧x≤b)=(fun x:α=>c<x∧x≤d) ↔ a=c∧b=d :=
  ⟨eqIocEndpoints h,fun ⟨rfl,rfl⟩=>rfl⟩
end Peanlib.CloudIntervalEndpoint
