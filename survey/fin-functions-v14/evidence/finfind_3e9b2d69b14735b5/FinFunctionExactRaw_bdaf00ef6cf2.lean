import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bdaf00ef6cf2 : type_of% @List.length_erase_add_one := by
  intro α inst inst2 a l ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ListFirstShape.eraseElemLen certificate l a ha
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_bdaf00ef6cf2
