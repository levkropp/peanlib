import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_394a3b77a10d : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∃ k, p k), ∀ i : Fin n, i≤Peanlib.FinFindClean.find p h ↔ ∀ m<i, ¬p m := by
  intro n p inst h i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.leFindIff certificate p h i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_394a3b77a10d
