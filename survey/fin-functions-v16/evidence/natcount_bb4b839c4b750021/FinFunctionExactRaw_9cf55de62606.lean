import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListSliceShape
import Mathlib.Data.List.TakeDrop
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9cf55de62606 : type_of% @List.length_dropSlice := by
  intro α i j l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSliceShape.sliceLength certificate i j l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9cf55de62606
