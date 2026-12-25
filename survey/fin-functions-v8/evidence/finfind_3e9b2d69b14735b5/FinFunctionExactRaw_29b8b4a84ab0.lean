import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_29b8b4a84ab0 : type_of% @Nat.find_spec := by
  intro p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.spec certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_29b8b4a84ab0
