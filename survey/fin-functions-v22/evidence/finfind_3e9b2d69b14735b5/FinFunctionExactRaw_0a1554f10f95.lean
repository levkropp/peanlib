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
theorem exact_0a1554f10f95 : type_of% @List.IsPrefix.mem_iff_idxOf_lt_length := by
  intro α l r inst lawful h a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.prefixMemIff certificate l r h a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_0a1554f10f95
