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
import ListSubpermCount
import ListPermAuxCount
import ListOffDiagCount
import Mathlib.Data.List.OffDiag
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_311574b2a268 : type_of% @List.count_offDiag_eq_mul_sub_ite := by
  intro α d l a b
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagCount.offDiagCount certificate l a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_311574b2a268
