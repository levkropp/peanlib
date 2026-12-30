import CompareTagExact
import Mathlib.Order.Defs.LinearOrder
namespace Peanlib.CloudCompareBridge
open Peanlib.CompareTagExact
universe u
variable {A:Type u} [l:LinearOrder A] {a b:A}
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedDecEq : DecidableEq A := l.toDecidableEq
local instance (priority:=3000) suppliedOrd : Ord A := l.toOrd
theorem cmpOfLessEq (a b:A) : cmp a b=compareOfLessAndEq a b := by
  cases h:cmp a b with
  | lt=>have e: a<b := (cmpLtIffCF a b).mp h
        rw [compareOfLessAndEq,if_pos e]
  | eq=>have e:a=b := (cmpEqIffCF a b).mp h
        subst b; rw [compareOfLessAndEq,if_neg (lt_irrefl a),if_pos rfl]
  | gt=>have e:b<a := (cmpGtIffCF a b).mp h
        rw [compareOfLessAndEq,if_neg (lt_asymm e),if_neg (ne_of_gt e)]
theorem cmpEqCompare (a b:A) : cmp a b=compare a b := (cmpOfLessEq a b).trans (l.compare_eq_compareOfLessAndEq a b).symm
theorem compareLt : compare a b=.lt↔a<b := by rw [←cmpEqCompare];exact cmpLtIffCF a b
theorem compareEq : compare a b=.eq↔a=b := by rw [←cmpEqCompare];exact cmpEqIffCF a b
theorem compareGt : compare a b=.gt↔b<a := by rw [←cmpEqCompare];exact cmpGtIffCF a b
theorem compareLe : compare a b≠.gt↔a≤b := by
  constructor
  · intro h
    cases e:cmp a b with
    | lt=>exact ((cmpLtIffCF a b).mp e).le
    | eq=>exact le_of_eq ((cmpEqIffCF a b).mp e)
    | gt=>exact False.elim (h ((cmpEqCompare a b).symm.trans e))
  · intro h e;exact not_le_of_gt (compareGt.mp e) h
theorem compareGe : compare a b≠.lt↔b≤a := by
  constructor
  · intro h
    cases e:cmp a b with
    | lt=>exact False.elim (h ((cmpEqCompare a b).symm.trans e))
    | eq=>exact le_of_eq ((cmpEqIffCF a b).mp e).symm
    | gt=>exact ((cmpGtIffCF a b).mp e).le
  · intro h e;exact not_le_of_gt (compareLt.mp e) h
theorem compareIff (a b:A) {o:Ordering} : compare a b=o↔o.Compares a b := by
  cases o
  · exact compareLt
  · exact compareEq
  · exact compareGt
end Peanlib.CloudCompareBridge
