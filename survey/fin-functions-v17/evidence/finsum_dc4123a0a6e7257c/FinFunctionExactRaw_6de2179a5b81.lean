import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import Mathlib.Data.List.OffDiag
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6de2179a5b81 : type_of% @List.length_offDiag' := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListProductShape.offDiagLength certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6de2179a5b81
