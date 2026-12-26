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
theorem exact_c6d178c02dee : type_of% @List.idxOf_getLast := by
  intro α inst lawful l h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexRange.idxGetLast certificate l h hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c6d178c02dee
