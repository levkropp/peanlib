import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import Mathlib.Data.List.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6dc0ee64d0f7 : type_of% @List.countP_lt_length_iff := by
  intro α l p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBoolCount.ltLength certificate l p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6dc0ee64d0f7
