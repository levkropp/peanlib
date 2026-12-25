import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import Mathlib.Data.List.Defs
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_885cec0e15dd : type_of% @List.length_mapAccumr₂ := by
  intro α β γ δ f l r s
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnitShape.accum2Length certificate f l r s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_885cec0e15dd
