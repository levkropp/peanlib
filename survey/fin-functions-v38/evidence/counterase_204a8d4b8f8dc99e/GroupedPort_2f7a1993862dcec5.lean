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
import ListPermAuxCount
import Mathlib.Data.List.Permutation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2f7a1993862d : type_of% @List.count_permutations'Aux_self := by
  intro α d l x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermAuxCount.auxCount certificate l x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2f7a1993862d
