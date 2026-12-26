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
theorem exact_2d951ad6a90f : type_of% @List.get_bijective_iff := by
  intro α l d law
  have certificate := Replay.exportedNegative
  exact Peanlib.ListNodupCount.getBijective certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2d951ad6a90f
