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
import Mathlib.Data.List.MinMax
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_91a42edd5f29 : type_of% @List.foldl_argAux_eq_none := by
  intro α R inst l o
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.foldNone certificate R l o

theorem exact_7cf645e32d49 : type_of% @List.not_of_mem_foldl_argAux := by
  intro α R inst l irr tr a m o ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.memberNoBetter certificate R irr tr l o a m ha hm

theorem exact_737af20af816 : type_of% @List.argmax_eq_none := by
  intro α β inst inst2 f l
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.maxNone certificate f l

theorem exact_a19207649f04 : type_of% @List.argmax_mem := by
  intro α β inst inst2 f l m h
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.maxMem certificate f l m h

theorem exact_3198d401758c : type_of% @List.not_lt_of_mem_argmax := by
  intro α β inst inst2 f l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.maxNoBetter certificate f l a m ha hm

theorem exact_0ce3ff4ae825 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {a m:α},a∈l→m∈@List.argmax α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l→@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f a) (f m) := by
  intro α β inst f l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.maxLe certificate f l a m ha hm

theorem exact_65fc4c6e1c21 : type_of% @List.argmin_eq_none := by
  intro α β inst inst2 f l
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.minNone certificate f l

theorem exact_ba83fe7130a6 : type_of% @List.argmin_mem := by
  intro α β inst inst2 f l m h
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.minMem certificate f l m h

theorem exact_851488aad0bf : type_of% @List.not_lt_of_mem_argmin := by
  intro α β inst inst2 f l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.minNoBetter certificate f l a m ha hm

theorem exact_be26ae0d1378 : ∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {a m:α},a∈l→m∈@List.argmin α β Peanlib.ArgMaxExact.directPre (@LinearOrder.toDecidableLT β o) f l→@LE.le β Peanlib.ArgMaxExact.directPre.toLE (f m) (f a) := by
  intro α β inst f l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ArgMaxExact.minLe certificate f l a m ha hm
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_91a42edd5f29
#print axioms Peanlib.FinFunctionExact.exact_7cf645e32d49
#print axioms Peanlib.FinFunctionExact.exact_737af20af816
#print axioms Peanlib.FinFunctionExact.exact_a19207649f04
#print axioms Peanlib.FinFunctionExact.exact_3198d401758c
#print axioms Peanlib.FinFunctionExact.exact_0ce3ff4ae825
#print axioms Peanlib.FinFunctionExact.exact_65fc4c6e1c21
#print axioms Peanlib.FinFunctionExact.exact_ba83fe7130a6
#print axioms Peanlib.FinFunctionExact.exact_851488aad0bf
#print axioms Peanlib.FinFunctionExact.exact_be26ae0d1378
