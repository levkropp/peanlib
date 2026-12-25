import Replay
import FinTableSupport
import FinPredicateSupport
import NatGreatest
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_254b923640d1 : type_of% @Nat.le_findGreatest := by
  intro m P inst n hmb hm
  have certificate := Replay.exportedNegative
  exact Peanlib.NatGreatest.leGreatest certificate P n m hmb hm
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_254b923640d1
