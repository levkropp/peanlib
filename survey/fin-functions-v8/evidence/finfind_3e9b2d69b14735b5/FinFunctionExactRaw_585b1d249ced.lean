import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_585b1d249ced : type_of% @Nat.find_mono_of_le := by
  intro p q inst inst2 x hx hpq
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.monoLe certificate p q x hx hpq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_585b1d249ced
