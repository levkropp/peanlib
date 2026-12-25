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
theorem exact_757dc72c2743 : type_of% @Nat.count_monotone := by
  intro p inst a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.mono certificate p a b h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_757dc72c2743
