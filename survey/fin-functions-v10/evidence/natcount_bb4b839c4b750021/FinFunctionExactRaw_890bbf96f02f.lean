import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_890bbf96f02f : type_of% @Nat.count_true := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountExtra.countTrue certificate n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_890bbf96f02f
