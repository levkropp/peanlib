import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_411c53d46541 : type_of% @Nat.findGreatest_mono := by
  intro m P Q inst n inst2 h hm
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.mono certificate P Q h m n hm
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_411c53d46541
