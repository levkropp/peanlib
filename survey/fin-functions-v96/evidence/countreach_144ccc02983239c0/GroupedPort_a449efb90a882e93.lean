import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListOptionShape
import OptionReachExact
import Mathlib.Data.List.ReduceOption
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a449efb90a88 : type_of% @List.reduceOption_eq_append_iff := by
  intro α l p q
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.appendIff certificate l p q
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a449efb90a88
