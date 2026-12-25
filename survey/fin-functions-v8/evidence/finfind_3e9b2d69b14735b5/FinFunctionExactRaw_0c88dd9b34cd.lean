import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_0c88dd9b34cd : type_of% @Nat.find_le := by
  intro n p inst h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.leOfPos certificate p h n hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_0c88dd9b34cd
