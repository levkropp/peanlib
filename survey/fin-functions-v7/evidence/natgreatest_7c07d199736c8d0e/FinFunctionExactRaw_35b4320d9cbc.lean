import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_35b4320d9cbc : type_of% @Nat.findGreatest_pos := by
  intro k P inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.pos certificate P k
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_35b4320d9cbc
