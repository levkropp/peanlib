import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7335f81e2daa : type_of% @Nat.findGreatest_eq_zero_iff := by
  intro k P inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.eqZeroIff certificate P k
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7335f81e2daa
