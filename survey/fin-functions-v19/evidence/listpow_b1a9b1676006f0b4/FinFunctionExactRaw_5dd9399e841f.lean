import Replay
import FinTableSupport
import ListPowerShape
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5dd9399e841f : type_of% @List.length_sublists := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPowerShape.sublistsLength certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5dd9399e841f
