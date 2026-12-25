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
theorem exact_41833b6a980a : type_of% @List.reduceOption_length_eq_iff := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOptionShape.reduceEq certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_41833b6a980a
