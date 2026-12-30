import CompareTagExact
import Mathlib.Order.SuccPred.Limit
namespace Peanlib.CloudLimitCuts
open Peanlib.CompareTagExact Order Set
universe u
variable {A:Type u} {a b:A} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem tri (x y:A) : x<y∨x=y∨y<x := by
  cases h:cmp x y with
  | lt=>exact Or.inl ((cmpLtIffCF x y).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF x y).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF x y).mp h))
private theorem leNoGt {x y:A} (h:¬y<x) : x≤y := by
  obtain q|q|q:=tri x y
  · exact q.le
  · exact le_of_eq q
  · exact False.elim (h q)
private theorem ltOfLeNe {x y:A} (h:x≤y) (e:x≠y) : x<y := by
  obtain q|q|q:=tri x y
  · exact q
  · exact False.elim (e q)
  · exact False.elim (not_le_of_gt q h)
private theorem coverLeft {a b c:A} (h:CovBy a b) (e:c<b) : c≤a := leNoGt (fun f=>h.2 f e)
private theorem coverRight {a b c:A} (h:CovBy a b) (e:a<c) : b≤c := leNoGt (fun f=>h.2 e f)
theorem succPreCut (h:IsSuccPrelimit a) : a≤b↔∀c<a,c≤b := by
  constructor
  · intro e c hc;exact le_trans hc.le e
  · intro H
    apply leNoGt
    intro e
    apply h b
    exact ⟨e,fun c hbc hca=>not_le_of_gt hbc (H c hca)⟩
theorem predPreCut (h:IsPredPrelimit a) : b≤a↔∀c,a<c→b≤c := by
  constructor
  · intro e c hc;exact le_trans e hc.le
  · intro H
    apply leNoGt
    intro e
    apply h b
    exact ⟨e,fun c hac hcb=>not_le_of_gt hcb (H c hac)⟩
theorem succLimitCut (h:IsSuccLimit a) : a≤b↔∀c<a,c≤b := succPreCut h.isSuccPrelimit
theorem predLimitCut (h:IsPredLimit a) : b≤a↔∀c,a<c→b≤c := predPreCut h.isPredPrelimit
theorem succPreLUB (h:IsSuccPrelimit a) : IsLUB (Iio a) a :=
  ⟨fun _ e=>e.le,fun b e=>(succPreCut h).mpr fun c hc=>e hc⟩
theorem predPreGLB (h:IsPredPrelimit a) : IsGLB (Ioi a) a :=
  ⟨fun _ e=>e.le,fun b e=>(predPreCut h).mpr fun c hc=>e hc⟩
theorem succLimitLUB (h:IsSuccLimit a) : IsLUB (Iio a) a := succPreLUB h.isSuccPrelimit
theorem predLimitGLB (h:IsPredLimit a) : IsGLB (Ioi a) a := predPreGLB h.isPredPrelimit
theorem lubIffSuccPre : IsLUB (Iio a) a↔IsSuccPrelimit a := by
  constructor
  · intro h b e
    exact not_le_of_gt e.1 (h.2 fun c hc=>coverLeft e hc)
  · exact succPreLUB
theorem glbIffPredPre : IsGLB (Ioi a) a↔IsPredPrelimit a := by
  constructor
  · intro h b e
    exact not_le_of_gt e.1 (h.2 fun c hc=>coverRight e hc)
  · exact predPreGLB
theorem lubNotMemPre {s:Set A} (h:IsLUB s a) (ha:a∉s) : IsSuccPrelimit a := by
  intro b e
  have H : a≤b := h.2 (fun c hc=>coverLeft e (ltOfLeNe (h.1 hc) (fun k=>ha (k ▸ hc))))
  exact not_le_of_gt e.1 H
theorem glbNotMemPre {s:Set A} (h:IsGLB s a) (ha:a∉s) : IsPredPrelimit a := by
  intro b e
  have H : b≤a := h.2 (fun c hc=>coverRight e (ltOfLeNe (h.1 hc) (fun k=>ha (k.symm ▸ hc))))
  exact not_le_of_gt e.1 H
theorem lubNotMemLimit {s:Set A} (h:IsLUB s a) (hs:s.Nonempty) (ha:a∉s) : IsSuccLimit a := by
  refine ⟨?_,lubNotMemPre h ha⟩
  intro e
  obtain ⟨b,hb⟩:=hs
  have q:=ltOfLeNe (h.1 hb) (fun k=>ha (k ▸ hb))
  exact not_le_of_gt q (e q.le)
theorem glbNotMemLimit {s:Set A} (h:IsGLB s a) (hs:s.Nonempty) (ha:a∉s) : IsPredLimit a := by
  refine ⟨?_,glbNotMemPre h ha⟩
  intro e
  obtain ⟨b,hb⟩:=hs
  have q:=ltOfLeNe (h.1 hb) (fun k=>ha (k.symm ▸ hb))
  exact not_le_of_gt q (e q.le)
section
variable [SuccOrder A]
theorem preLeSucc (h:IsSuccPrelimit b) : b≤succ a↔b≤a := by
  constructor
  · intro e
    apply leNoGt
    intro ab
    apply h a
    exact ⟨ab,fun c ac cb=>not_le_of_gt cb (le_trans e (SuccOrder.succ_le_of_lt ac))⟩
  · intro e;exact le_trans e (SuccOrder.le_succ a)
theorem limitLeSucc (h:IsSuccLimit b) : b≤succ a↔b≤a := preLeSucc h.isSuccPrelimit
end
end Peanlib.CloudLimitCuts
