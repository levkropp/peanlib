import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_477c9eb8a522 : type_of% @Nat.find_comp_succ := by
  intro p inst h1 h2 h0
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.compSucc certificate p h1 h2 h0
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_477c9eb8a522
