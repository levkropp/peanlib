import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import ListIndexShape
import ListIndexRange
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_48a7191a5f65 : type_of% @List.mem_take_iff_idxOf_lt := by
  intro α inst lawful a n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexRange.memTakeIff certificate l a n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_48a7191a5f65
