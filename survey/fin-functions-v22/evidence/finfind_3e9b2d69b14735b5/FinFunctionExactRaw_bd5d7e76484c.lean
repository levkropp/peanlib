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
theorem exact_bd5d7e76484c : type_of% @List.IsPrefix.idxOf_eq_of_mem := by
  intro α l r inst lawful h a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.prefixEq certificate l r h a ha
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_bd5d7e76484c
