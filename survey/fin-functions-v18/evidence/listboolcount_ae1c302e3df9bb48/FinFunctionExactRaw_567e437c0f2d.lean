import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListOptionShape
import Mathlib.Data.List.ReduceOption
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_567e437c0f2d : type_of% @List.reduceOption_length_lt_iff := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOptionShape.reduceLt certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_567e437c0f2d
