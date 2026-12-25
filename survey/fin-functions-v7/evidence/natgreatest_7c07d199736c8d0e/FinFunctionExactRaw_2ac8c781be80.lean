import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2ac8c781be80 : type_of% @Nat.findGreatest_zero := by
  intro P inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.zero certificate P
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2ac8c781be80
