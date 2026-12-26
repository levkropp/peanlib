import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListSliceShape
import ListSplitCount
import Mathlib.Data.List.SplitLengths
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c78e55dac856 : type_of% @List.length_mem_splitLengths := by
  intro α l sz b h s hs
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSplitCount.memberBound certificate l sz b h s hs
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c78e55dac856
