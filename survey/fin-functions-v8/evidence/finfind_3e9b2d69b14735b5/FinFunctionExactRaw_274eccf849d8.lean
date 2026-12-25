import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_274eccf849d8 : type_of% @Nat.find_mono := by
  intro p q inst inst2 h hp hq
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.mono certificate p q h hp hq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_274eccf849d8
