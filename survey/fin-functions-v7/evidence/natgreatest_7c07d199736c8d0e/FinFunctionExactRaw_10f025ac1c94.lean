import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_10f025ac1c94 : type_of% @Nat.findGreatest_mono_left := by
  intro P Q inst inst2 h n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.monoLeft certificate P Q h n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_10f025ac1c94
