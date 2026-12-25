import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a8d487a706d9 : type_of% @Nat.findGreatest_eq_iff := by
  intro m k P inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.eqIff certificate P k m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a8d487a706d9
