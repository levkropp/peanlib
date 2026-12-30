import SuccPredLinearDraft
namespace Peanlib.CloudSuccPredLinearFollow
open Order Peanlib.CompareTagExact Peanlib.CloudSuccPredLinear
universe u
variable {α:Type u} [l:LinearOrder α]
local instance (priority:=3000) suppliedPartial : PartialOrder α := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder α := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE α := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT α := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE α := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT α := l.toDecidableLT
set_option maxHeartbeats 0
private theorem tri (a b:α) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
section Pred
variable [PredOrder α] {a b:α}
theorem predLeIffNoMinSource (hb:¬IsMin b) (ha:¬IsMin a) : pred b≤pred a↔b≤a :=
  predLeIffNoMin hb ha
theorem predLtIffNoMinSource (hb:¬IsMin b) (ha:¬IsMin a) : pred b<pred a↔b<a :=
  predLtIffNoMin hb ha
theorem predLeIffSource [NoMinOrder α] : pred b≤pred a↔b≤a := predLeIff
theorem predLtIffSource [NoMinOrder α] : pred b<pred a↔b<a := predLtIff
theorem notMaxPred [Nontrivial α] (a:α) : ¬IsMax (pred a) := by
  intro hmax
  have hpa : pred a≤a := PredOrder.pred_le a
  have hap : a≤pred a := hmax hpa
  have hmin : IsMin a := PredOrder.min_of_le_pred hap
  have allEq (x:α) : a=x := by
    obtain h|h|h:=tri a x
    · have le : x≤pred a := hmax (le_trans hpa h.le)
      exact False.elim (not_le_of_gt h (le_trans le hpa))
    · exact h
    · exact False.elim (not_le_of_gt h (hmin h.le))
  obtain ⟨x,y,hxy⟩:=Nontrivial.exists_pair_ne (α:=α)
  exact hxy ((allEq x).symm.trans (allEq y))
end Pred
section Succ
variable [SuccOrder α] {a:α}
theorem notMinSucc [Nontrivial α] (a:α) : ¬IsMin (succ a) := by
  intro hmin
  have has : a≤succ a := SuccOrder.le_succ a
  have hsa : succ a≤a := hmin has
  have hmax : IsMax a := SuccOrder.max_of_succ_le hsa
  have allEq (x:α) : a=x := by
    obtain h|h|h:=tri a x
    · exact False.elim (not_le_of_gt h (hmax h.le))
    · exact h
    · have le : succ a≤x := hmin (le_trans h.le has)
      exact False.elim (not_le_of_gt h (le_trans has le))
  obtain ⟨x,y,hxy⟩:=Nontrivial.exists_pair_ne (α:=α)
  exact hxy ((allEq x).symm.trans (allEq y))
variable [OrderBot α]
theorem ltSuccBot [NoMaxOrder α] : a<succ (⊥:α)↔a=⊥ :=
  (ltSucc (a:=a) (b:=⊥)).trans ⟨fun h=>le_antisymm h bot_le,fun e=>le_of_eq e⟩
theorem leSuccBot : a≤succ (⊥:α)↔a=⊥∨a=succ ⊥ :=
  (leSuccSplit (a:=a) (b:=⊥)).trans ⟨
    fun h=>h.elim Or.inr (fun q=>Or.inl (le_antisymm q bot_le)),
    fun h=>h.elim (fun q=>Or.inr (le_of_eq q)) Or.inl⟩
end Succ
end Peanlib.CloudSuccPredLinearFollow
