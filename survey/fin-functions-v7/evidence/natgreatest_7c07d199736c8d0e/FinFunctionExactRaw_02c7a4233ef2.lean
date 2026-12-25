import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_02c7a4233ef2 : type_of% @Nat.findGreatest_of_not := by
  intro P inst n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.ofNot certificate P n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_02c7a4233ef2
