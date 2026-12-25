import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import Mathlib.Data.List.SplitLengths
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3d79d2013a99 : type_of% @List.length_splitLengths := by
  intro α l sz
  have certificate := Replay.exportedNegative
  exact Peanlib.ListProductShape.splitLength certificate l sz
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_3d79d2013a99
