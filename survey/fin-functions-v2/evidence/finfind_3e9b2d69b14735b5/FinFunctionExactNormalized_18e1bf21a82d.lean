import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_18e1bf21a82d : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∃ k, p k), ∀ {j : Fin n}, p j → Peanlib.FinFindClean.find p h ≤ j := by
  intro n p inst h j hj
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.leOfPos certificate p h j hj
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_18e1bf21a82d
