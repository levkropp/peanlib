import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import ListIndexShape
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2aa527e91f78 : type_of% @List.idxOf_of_notMem := by
  intro α inst lawful l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.idxAbsent certificate l a h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2aa527e91f78
