import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_fcd68a098e06 : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∃ k, p k), ∀ i : Fin n, Peanlib.FinFindClean.find p h<i ↔ ∃ m<i, p m := by
  intro n p inst h i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.ltIff certificate p h i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_fcd68a098e06
