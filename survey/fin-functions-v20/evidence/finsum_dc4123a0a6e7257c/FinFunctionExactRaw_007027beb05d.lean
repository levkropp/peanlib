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
theorem exact_007027beb05d : type_of% @List.length_permutations'Aux := by
  intro α s x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermutationLength.primeLength certificate s x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_007027beb05d
