import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListNodupCount
import Mathlib.Data.List.Nodup
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_40cd5a8bbd70 : type_of% @List.nodup_iff_count_eq_one := by
  intro α l d law
  have certificate := Replay.exportedNegative
  exact Peanlib.ListNodupCount.nodupOne certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_40cd5a8bbd70
