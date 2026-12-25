import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d8693e6a58dc : type_of% @Nat.findGreatest_le := by
  intro P inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.le certificate P n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d8693e6a58dc
