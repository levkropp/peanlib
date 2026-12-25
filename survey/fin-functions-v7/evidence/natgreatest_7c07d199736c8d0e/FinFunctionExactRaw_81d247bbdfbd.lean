import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_81d247bbdfbd : type_of% @Nat.findGreatest_mono_right := by
  intro P inst m n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.monoRight certificate P m n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_81d247bbdfbd
