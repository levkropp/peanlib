import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4dc0cb8a76c8 : type_of% @Nat.lt_find_iff := by
  intro p inst h n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.ltFindIff certificate p h n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4dc0cb8a76c8
