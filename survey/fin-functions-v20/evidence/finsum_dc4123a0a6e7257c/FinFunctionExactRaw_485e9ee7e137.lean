import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import ListPermutationLength
import Mathlib.Data.List.Permutation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_485e9ee7e137 : type_of% @List.length_foldr_permutationsAux2' := by
  intro α t ts r L n h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermutationLength.foldLength certificate t ts r L n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_485e9ee7e137
