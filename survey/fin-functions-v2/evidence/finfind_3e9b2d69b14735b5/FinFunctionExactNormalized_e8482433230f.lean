import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e8482433230f : ∀ {n:Nat} {p:Fin (n+1)→Prop} [DecidablePred p] (h:∃k,p k), Peanlib.FinFindClean.find p h=⟨0,Nat.succ_pos n⟩ ↔ p ⟨0,Nat.succ_pos n⟩ := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.eqZero certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e8482433230f
