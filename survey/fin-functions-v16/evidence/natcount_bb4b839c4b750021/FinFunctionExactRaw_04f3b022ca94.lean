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
theorem exact_04f3b022ca94 : type_of% @List.length_dropSlice_lt := by
  intro α i j hj l hi
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSliceShape.sliceLt certificate i j hj l hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_04f3b022ca94
