import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import ListIcoLength
import Mathlib.Data.List.Intervals
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a1b6393e76a2 : type_of% @List.Ico.length := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIcoLength.icoLength certificate n m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a1b6393e76a2
