import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_fd9f273dcd38 : ∀ {n:Nat} {p:Fin n→Bool} {i:Fin n}, i ∈ Peanlib.FinOptionFind.find p ↔ p i=true ∧ ∀ j:Fin n, j<i→¬p j=true := by
  intro n p i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.memIff certificate p i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_fd9f273dcd38
