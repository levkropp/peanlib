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
theorem exact_3b5ab4b3e44c : type_of% @List.length_mapAccumr := by
  intro α β γ f l s
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnitShape.accumLength certificate f l s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_3b5ab4b3e44c
