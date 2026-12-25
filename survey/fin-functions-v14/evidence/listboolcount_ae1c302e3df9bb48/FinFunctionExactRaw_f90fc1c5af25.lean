import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f90fc1c5af25 : type_of% @List.length_eq_length_filter_add := by
  intro α l p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBoolCount.partition certificate l p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f90fc1c5af25
