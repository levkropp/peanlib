import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e8da3612a5c4 : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] {i : Fin n} (h : ∃ k, p k), Peanlib.FinFindClean.find p h=i ↔ p i ∧ ∀ j<i, ¬p j := by
  intro n p inst i h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.eqIff certificate p h i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e8da3612a5c4
