import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_748b4c942b82 : type_of% @List.length_eraseIdx_add_one := by
  intro α l i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.ListEraseIndex.eraseLength certificate l i hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_748b4c942b82
