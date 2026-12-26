import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListEraseIndex
import ListNodupCount
import ListDedupCount
import ListCountErase
import ListCountMap
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_caa899f8b740 : type_of% @List.count_map_of_injective := by
  intro α β d law d2 law2 l f hf a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListCountMap.countMap certificate l f hf a

theorem exact_877f9cd47f7e : type_of% @List.count_eq_count_filter_add := by
  intro α d P inst l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListCountMap.partCount certificate P l a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_caa899f8b740
#print axioms Peanlib.FinFunctionExact.exact_877f9cd47f7e
