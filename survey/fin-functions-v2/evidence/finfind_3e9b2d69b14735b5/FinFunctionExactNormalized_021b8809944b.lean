import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_021b8809944b : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∃ k, p k), p (Peanlib.FinFindClean.find p h) := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.spec certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_021b8809944b
