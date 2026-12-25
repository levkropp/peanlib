import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import ListSelectLength
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c89994c61acc : type_of% @List.length_of_sublistsLen := by
  intro α k l s h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSelectLength.selectLength certificate l s k h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c89994c61acc
