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
theorem exact_05f5cc938a20 : type_of% @List.count_lt_length_iff := by
  intro α inst inst2 l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBoolCount.countLtLength certificate l a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_05f5cc938a20
