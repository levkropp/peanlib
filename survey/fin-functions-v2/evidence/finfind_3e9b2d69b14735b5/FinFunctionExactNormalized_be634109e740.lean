import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_be634109e740 : ∀ {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q], ∀ {hp:∃i,p i} {hq:∃i,q i}, (∀ {i}, p i↔q i) → Peanlib.FinFindClean.find p hp=Peanlib.FinFindClean.find q hq := by
  intro n p q inst inst2 hp hq h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.congrAll certificate p q hp hq h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_be634109e740
