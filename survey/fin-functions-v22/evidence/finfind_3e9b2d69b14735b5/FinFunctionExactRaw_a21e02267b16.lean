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
theorem exact_a21e02267b16 : type_of% @List.IsSuffix.idxOf_add_length_le := by
  intro α l r inst lawful h a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.suffixAdd certificate l r h a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a21e02267b16
