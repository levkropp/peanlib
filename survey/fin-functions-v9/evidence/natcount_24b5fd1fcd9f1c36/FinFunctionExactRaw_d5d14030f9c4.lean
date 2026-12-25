import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d5d14030f9c4 : type_of% @Nat.count_zero := by
  intro p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.zero certificate p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d5d14030f9c4
