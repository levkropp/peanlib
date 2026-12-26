import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import NatRangeSubperm
import ReplicateExact
import RevzipExact
import TakeBoundaryExact
import InitsTailsExact
import ArgMaxExact
import ArgMaxConsExact
import Mathlib.Data.List.MinMax
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_923c765018b0 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (a:α) (l:List α),@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f (a::l)=Option.casesOn (@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l) (some a) (fun b=>@ite (Option α) (@LT.lt β Peanlib.ArgMaxExact.directPre.toLT (f a) (f b)) ((@LinearOrder.toDecidableLT β o) (f a) (f b)) (some b) (some a)) := by
  intro α β inst f a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.maxCons certificate f a l

theorem exact_a9dea1c18857 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} [DecidableEq α] {l:List α} {m:α},m∈(@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l)→∀ {a:α},a∈l→@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a)→l.idxOf m≤l.idxOf a := by
  intro α β inst f deq l m hm a ha hle
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.maxEarliest certificate f l m a hm ha hle

theorem exact_33a282895cad : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {m:α} [DecidableEq α],m∈(@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l)↔m∈l ∧ (∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m)) ∧ ∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a)→l.idxOf m≤l.idxOf a := by
  intro α β inst f l m deq
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.maxCharacter certificate f l m

theorem exact_999c974aed92 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {m:α} [DecidableEq α],@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l=some m↔m∈l ∧ (∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m)) ∧ ∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a)→l.idxOf m≤l.idxOf a := by
  intro α β inst f l m deq
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.maxCharacter certificate f l m

theorem exact_391dec31182f : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (a:α) (l:List α),@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f (a::l)=Option.casesOn (@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l) (some a) (fun b=>@ite (Option α) (@LT.lt β Peanlib.ArgMaxExact.directPre.toLT (f b) (f a)) ((@LinearOrder.toDecidableLT β o) (f b) (f a)) (some b) (some a)) := by
  intro α β inst f a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.minCons certificate f a l

theorem exact_afb7b25f77a4 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} [DecidableEq α] {l:List α} {m:α},m∈(@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l)→∀ {a:α},a∈l→@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m)→l.idxOf m≤l.idxOf a := by
  intro α β inst f deq l m hm a ha hle
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.minEarliest certificate f l m a hm ha hle

theorem exact_97f017871755 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {m:α} [DecidableEq α],m∈(@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l)↔m∈l ∧ (∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a)) ∧ ∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m)→l.idxOf m≤l.idxOf a := by
  intro α β inst f l m deq
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.minCharacter certificate f l m

theorem exact_c8271ac97c5b : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {m:α} [DecidableEq α],@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l=some m↔m∈l ∧ (∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a)) ∧ ∀ a∈l,@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m)→l.idxOf m≤l.idxOf a := by
  intro α β inst f l m deq
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxConsExact.minCharacter certificate f l m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_923c765018b0
#print axioms Peanlib.FinFunctionExact.exact_a9dea1c18857
#print axioms Peanlib.FinFunctionExact.exact_33a282895cad
#print axioms Peanlib.FinFunctionExact.exact_999c974aed92
#print axioms Peanlib.FinFunctionExact.exact_391dec31182f
#print axioms Peanlib.FinFunctionExact.exact_afb7b25f77a4
#print axioms Peanlib.FinFunctionExact.exact_97f017871755
#print axioms Peanlib.FinFunctionExact.exact_c8271ac97c5b
