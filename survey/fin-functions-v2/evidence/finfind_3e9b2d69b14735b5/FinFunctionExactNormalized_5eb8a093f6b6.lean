import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5eb8a093f6b6 : ∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] {i : Fin n} (hi : p i), Peanlib.FinFindClean.find p ⟨i,hi⟩ ≤ i := by
  intro n p inst i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.leOfPos certificate p ⟨i,hi⟩ i hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5eb8a093f6b6
