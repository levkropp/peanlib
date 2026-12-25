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
theorem exact_096f6d69247f : type_of% @List.length_eraseP_add_one := by
  intro α p l a ha hp
  have certificate := Replay.exportedNegative
  exact Peanlib.ListFirstShape.eraseLen certificate p l a ha hp
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_096f6d69247f
