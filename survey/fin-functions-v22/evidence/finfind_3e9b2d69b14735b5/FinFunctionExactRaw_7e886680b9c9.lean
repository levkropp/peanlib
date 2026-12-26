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
theorem exact_7e886680b9c9 : type_of% @List.idxOf_append_of_notMem := by
  intro α l r inst lawful a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.idxAppendAbsent certificate l r a h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e886680b9c9
