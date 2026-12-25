import Replay
import FinTableSupport
import ListPowerShape
import ListPowerArrayShape
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_96adfd8f52e4 : type_of% @List.length_sublists' := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPowerArrayShape.sublistsPrimeLength certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_96adfd8f52e4
