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
theorem exact_6c4d0bba297b : type_of% @List.length_eq_reduceOption_length_add_filter_none := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOptionShape.optionPartition certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6c4d0bba297b
