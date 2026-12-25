import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import NatLeastFind
import Mathlib.Order.Nat
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_38dc8f27069d : type_of% @Nat.isLeast_find := by
  intro p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeastFind.least certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_38dc8f27069d
