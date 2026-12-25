import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c82404425217 : type_of% @Nat.findGreatest_of_ne_zero := by
  intro m P inst n h h0
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.ofNeZero certificate P n m h h0
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c82404425217
