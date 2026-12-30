import CompareTagExact
import Mathlib.Order.Cover
namespace Peanlib.CloudCoverCuts
open Peanlib.CompareTagExact
universe u
variable {A:Type u} [l:LinearOrder A] {a b c:A}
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
theorem weakCoverLe (hab:WCovBy a b) (hcb:c<b) : c≤a := by
  obtain h|h|h:=tri c a
  · exact h.le
  · exact le_of_eq h
  · exact False.elim (hab.2 h hcb)
theorem coverLe (hab:CovBy a b) : c<b→c≤a := weakCoverLe ⟨hab.1.le,hab.2⟩
theorem uniqueLeft (ha:CovBy a c) (hb:CovBy b c) : a=b := le_antisymm (coverLe hb ha.1) (coverLe ha hb.1)
theorem eqBetween {x:A} (hab:CovBy a b) (hbc:CovBy b c) (hax:a<x) (hxc:x<c) : x=b := by
  obtain h|h|h:=tri x b
  · exact False.elim (hab.2 hax h)
  · exact h
  · exact False.elim (hbc.2 h hxc)
theorem coverIffLtLe {x y:A} : CovBy x y↔∀{z:A},z<y↔z≤x := by
  constructor
  · intro h z
    exact ⟨coverLe h,fun e=>lt_of_le_of_lt e h.1⟩
  · intro h
    exact ⟨(h (z:=x)).mpr le_rfl,fun z e f=>not_le_of_gt e ((h (z:=z)).mp f)⟩
theorem coverIffLeLt {x y:A} : CovBy x y↔∀{z:A},z≤x↔z<y := by
  constructor
  · intro h z
    have e : ∀{z:A},z<y↔z≤x := coverIffLtLe.mp h
    exact (e (z:=z)).symm
  · intro h;exact coverIffLtLe.mpr (fun {z} => (h (z:=z)).symm)
theorem ltIffLeLeft {x y:A} (h:CovBy x y) : ∀{z:A},z<y↔z≤x := coverIffLtLe.mp h
theorem leIffLtLeft {x y:A} (h:CovBy x y) : ∀{z:A},z≤x↔z<y := coverIffLeLt.mp h
end Peanlib.CloudCoverCuts
