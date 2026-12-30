import CompareTagExact
import Mathlib.Order.SuccPred.Basic
namespace Peanlib.CloudSuccPredLinear
open Peanlib.CompareTagExact Order
universe u
variable {α:Type u} [l:LinearOrder α]
local instance (priority:=3000) suppliedPartial : PartialOrder α := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder α := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE α := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT α := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE α := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT α := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min α := l.toMin
local instance (priority:=3000) suppliedMax : Max α := l.toMax
set_option maxHeartbeats 0
private theorem tri (a b:α) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem leSplit {a b:α} (h:a≤b) : a=b∨a<b := by
  obtain q|q|q:=tri a b
  · exact Or.inr q
  · exact Or.inl q
  · exact False.elim (not_le_of_gt q h)
section Succ
variable [SuccOrder α]
private theorem succMono {a b:α} (h:a≤b) : succ a≤succ b := by
  obtain e|e:=leSplit h
  · subst b;exact le_rfl
  · exact le_trans (SuccOrder.succ_le_of_lt e) (SuccOrder.le_succ b)
private theorem ltSelfSucc {a:α} (ha:¬IsMax a) : a<succ a := by
  obtain e|e:=leSplit (SuccOrder.le_succ a)
  · exact False.elim (ha (SuccOrder.max_of_succ_le (le_of_eq e.symm)))
  · exact e
private theorem succBound {a b:α} (ha:¬IsMax a) : succ a≤b↔a<b :=
  ⟨fun h=>lt_of_lt_of_le (ltSelfSucc ha) h,SuccOrder.succ_le_of_lt⟩
theorem leOfLtSucc {a b:α} (h:a<succ b) : a≤b := by
  obtain q|q|q:=tri a b
  · exact q.le
  · exact le_of_eq q
  · exact False.elim (not_le_of_gt h (SuccOrder.succ_le_of_lt q))
theorem ltSuccIff {a b:α} (ha:¬IsMax a) : b<succ a↔b≤a :=
  ⟨leOfLtSucc,fun h=>lt_of_le_of_lt h (ltSelfSucc ha)⟩
theorem ltSuccIffPrime {a b:α} (hb:¬IsMax b) : b<succ a↔b≤a := by
  constructor
  · exact leOfLtSucc
  · intro h
    obtain e|e:=leSplit h
    · subst a;exact ltSelfSucc hb
    · exact lt_of_lt_of_le e (SuccOrder.le_succ a)
theorem succLtIffNoMax {a b:α} (ha:¬IsMax a) (hb:¬IsMax b) : succ a<succ b↔a<b :=
  (ltSuccIff hb).trans (succBound ha)
theorem succLeIffNoMax {a b:α} (ha:¬IsMax a) (hb:¬IsMax b) : succ a≤succ b↔a≤b :=
  (succBound ha).trans (ltSuccIff hb)
theorem succEqIffNoMax {a b:α} (ha:¬IsMax a) (hb:¬IsMax b) : succ a=succ b↔a=b := by
  constructor
  · intro h
    exact le_antisymm ((succLeIffNoMax ha hb).mp (le_of_eq h)) ((succLeIffNoMax hb ha).mp (le_of_eq h.symm))
  · intro h;subst b;exact rfl
theorem leSuccSplit {a b:α} : a≤succ b↔a=succ b∨a≤b := by
  constructor
  · intro h
    obtain q|q:=leSplit h
    · exact Or.inl q
    · exact Or.inr (leOfLtSucc q)
  · intro h
    obtain q|q:=h
    · exact le_of_eq q
    · exact le_trans q (SuccOrder.le_succ b)
theorem ltSuccSplit {a b:α} (hb:¬IsMax b) : a<succ b↔a=b∨a<b :=
  ⟨fun h=>leSplit ((ltSuccIff hb).mp h),fun h=>(ltSuccIff hb).mpr (h.elim le_of_eq (fun x=>x.le))⟩
theorem succMax (a b:α) : succ (max a b)=max (succ a) (succ b) := by
  rw [l.max_def,l.max_def]
  obtain q|q|q:=tri a b
  · rw [if_pos q.le,if_pos (succMono q.le)]
  · subst b;rw [if_pos le_rfl,if_pos le_rfl]
  · rw [if_neg (not_le_of_gt q)]
    have h:=succMono q.le
    by_cases k:succ a≤succ b
    · rw [if_pos k];exact le_antisymm k h
    · rw [if_neg k]
theorem succMin (a b:α) : succ (min a b)=min (succ a) (succ b) := by
  rw [l.min_def,l.min_def]
  obtain q|q|q:=tri a b
  · rw [if_pos q.le,if_pos (succMono q.le)]
  · subst b;rw [if_pos le_rfl,if_pos le_rfl]
  · rw [if_neg (not_le_of_gt q)]
    have h:=succMono q.le
    by_cases k:succ a≤succ b
    · rw [if_pos k];exact le_antisymm h k
    · rw [if_neg k]
private theorem noMax [NoMaxOrder α] (a:α) : ¬IsMax a := by
  intro h
  obtain ⟨b,hb⟩:=NoMaxOrder.exists_gt a
  exact not_le_of_gt hb (h hb.le)
section NoMax
variable {a b:α} [NoMaxOrder α]
theorem ltSucc : a<succ b↔a≤b := ltSuccIff (noMax b)
theorem succLeIff : succ a≤succ b↔a≤b := succLeIffNoMax (noMax a) (noMax b)
theorem succLtIff : succ a<succ b↔a<b := succLtIffNoMax (noMax a) (noMax b)
theorem succEqIff : succ a=succ b↔a=b := succEqIffNoMax (noMax a) (noMax b)
theorem succInjective : Function.Injective (succ:α→α) := fun _ _=>succEqIff.mp
theorem succNeIff : succ a≠succ b↔a≠b := ⟨fun h e=>h (succEqIff.mpr e),fun h e=>h (succEqIff.mp e)⟩
theorem ltSuccSplitNoMax : a<succ b↔a=b∨a<b := ltSuccSplit (noMax b)
theorem ltSuccSplitSwap : a<succ b↔b=a∨a<b :=
  ltSuccSplitNoMax.trans ⟨fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr,fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr⟩
end NoMax
end Succ
section Pred
variable [PredOrder α]
private theorem predMono {a b:α} (h:a≤b) : pred a≤pred b := by
  obtain e|e:=leSplit h
  · subst b;exact le_rfl
  · exact le_trans (PredOrder.pred_le a) (PredOrder.le_pred_of_lt e)
private theorem predLtSelf {a:α} (ha:¬IsMin a) : pred a<a := by
  obtain e|e:=leSplit (PredOrder.pred_le a)
  · exact False.elim (ha (PredOrder.min_of_le_pred (le_of_eq e.symm)))
  · exact e
private theorem predBound {a b:α} (hb:¬IsMin b) : a≤pred b↔a<b :=
  ⟨fun h=>lt_of_le_of_lt h (predLtSelf hb),PredOrder.le_pred_of_lt⟩
private theorem leOfPredLt {a b:α} (h:pred a<b) : a≤b := by
  obtain q|q|q:=tri a b
  · exact q.le
  · exact le_of_eq q
  · exact False.elim (not_le_of_gt h (PredOrder.le_pred_of_lt q))
private theorem predLtBound {a b:α} (ha:¬IsMin a) : pred a<b↔a≤b :=
  ⟨leOfPredLt,fun h=>lt_of_lt_of_le (predLtSelf ha) h⟩
theorem predMin (a b:α) : pred (min a b)=min (pred a) (pred b) := by
  rw [l.min_def,l.min_def]
  obtain q|q|q:=tri a b
  · rw [if_pos q.le,if_pos (predMono q.le)]
  · subst b;rw [if_pos le_rfl,if_pos le_rfl]
  · rw [if_neg (not_le_of_gt q)]
    have h:=predMono q.le
    by_cases k:pred a≤pred b
    · rw [if_pos k];exact le_antisymm h k
    · rw [if_neg k]
theorem predMax (a b:α) : pred (max a b)=max (pred a) (pred b) := by
  rw [l.max_def,l.max_def]
  obtain q|q|q:=tri a b
  · rw [if_pos q.le,if_pos (predMono q.le)]
  · subst b;rw [if_pos le_rfl,if_pos le_rfl]
  · rw [if_neg (not_le_of_gt q)]
    have h:=predMono q.le
    by_cases k:pred a≤pred b
    · rw [if_pos k];exact le_antisymm k h
    · rw [if_neg k]
theorem predLtIffNoMin {a b:α} (ha:¬IsMin a) (hb:¬IsMin b) : pred a<pred b↔a<b :=
  (predLtBound ha).trans (predBound hb)
theorem predLeIffNoMin {a b:α} (ha:¬IsMin a) (hb:¬IsMin b) : pred a≤pred b↔a≤b :=
  (predBound hb).trans (predLtBound ha)
theorem predEqIffNoMin {a b:α} (ha:¬IsMin a) (hb:¬IsMin b) : pred a=pred b↔a=b := by
  constructor
  · intro h
    exact le_antisymm ((predLeIffNoMin ha hb).mp (le_of_eq h)) ((predLeIffNoMin hb ha).mp (le_of_eq h.symm))
  · intro h;subst b;exact rfl
private theorem noMin [NoMinOrder α] (a:α) : ¬IsMin a := by
  intro h
  obtain ⟨b,hb⟩:=NoMinOrder.exists_lt a
  exact not_le_of_gt hb (h hb.le)
section NoMin
variable {a b:α} [NoMinOrder α]
theorem predLeIff : pred a≤pred b↔a≤b := predLeIffNoMin (noMin a) (noMin b)
theorem predLtIff : pred a<pred b↔a<b := predLtIffNoMin (noMin a) (noMin b)
theorem predEqIff : pred a=pred b↔a=b := predEqIffNoMin (noMin a) (noMin b)
theorem predInjective : Function.Injective (pred:α→α) := fun _ _=>predEqIff.mp
theorem predNeIff : pred a≠pred b↔a≠b := ⟨fun h e=>h (predEqIff.mpr e),fun h e=>h (predEqIff.mp e)⟩
end NoMin
end Pred
end Peanlib.CloudSuccPredLinear
