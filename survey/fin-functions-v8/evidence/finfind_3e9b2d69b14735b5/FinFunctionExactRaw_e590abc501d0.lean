import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e590abc501d0 : type_of% @Nat.find_min := by
  intro p inst h m hm
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.min certificate p h m hm
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e590abc501d0
