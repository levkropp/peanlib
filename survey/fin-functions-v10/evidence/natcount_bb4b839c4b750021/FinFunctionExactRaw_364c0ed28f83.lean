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
theorem exact_364c0ed28f83 : type_of% @Nat.count_succ' := by
  intro p inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountExtra.succHead certificate p n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_364c0ed28f83
