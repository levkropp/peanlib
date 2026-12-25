import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import Mathlib.Data.List.Iterate
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_96bad5610228 : type_of% @List.length_iterate := by
  intro α f a n
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnitShape.iterateLength certificate f a n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_96bad5610228
