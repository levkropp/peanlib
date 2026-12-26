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
theorem exact_4d111bef927b : type_of% @List.succ_idxOf_lt_length_of_mem_dropLast := by
  intro α inst lawful l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexRange.dropSucc certificate l a h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4d111bef927b
