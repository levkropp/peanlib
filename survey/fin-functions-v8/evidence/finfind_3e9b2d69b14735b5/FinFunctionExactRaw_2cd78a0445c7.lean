import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2cd78a0445c7 : type_of% @Nat.find_eq_iff := by
  intro m p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.eqIff certificate p h m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2cd78a0445c7
