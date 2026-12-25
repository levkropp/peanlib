import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ec0add7fdb85 : type_of% @Nat.findGreatest_is_greatest := by
  intro k P inst n hk hkb
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.greatest certificate P n k hk hkb
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_ec0add7fdb85
