import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import Mathlib.Data.List.ProdSigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2c05293c9b8e : type_of% @List.length_product := by
  intro α β l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListProductShape.productLength certificate l r
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2c05293c9b8e
