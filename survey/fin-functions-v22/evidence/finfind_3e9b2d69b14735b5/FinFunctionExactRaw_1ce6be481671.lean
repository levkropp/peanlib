import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import ListIndexShape
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1ce6be481671 : type_of% @List.idxOf_eq_length_iff := by
  intro α inst lawful a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.idxEqLength certificate l a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1ce6be481671
