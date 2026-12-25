import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a36d71b541b2 : type_of% @Nat.findGreatest_eq := by
  intro P inst n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.eq certificate P n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a36d71b541b2
