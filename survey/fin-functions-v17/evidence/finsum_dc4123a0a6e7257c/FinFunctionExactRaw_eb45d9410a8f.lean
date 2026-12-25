import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import Mathlib.Data.List.Infix
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_eb45d9410a8f : type_of% @List.length_inits := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListProductShape.initsLength certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_eb45d9410a8f
