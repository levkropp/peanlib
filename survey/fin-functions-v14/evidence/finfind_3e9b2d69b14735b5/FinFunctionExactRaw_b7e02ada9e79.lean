import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import Mathlib.Data.List.TakeWhile
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b7e02ada9e79 : type_of% @List.length_dropWhile_le := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListFirstShape.dropWhileBound certificate p l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b7e02ada9e79
