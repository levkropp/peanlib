import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d0ad4f13fd0f : type_of% @Nat.le_find_iff := by
  intro p inst h n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.leFindIff certificate p h n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d0ad4f13fd0f
