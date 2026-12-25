import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4ffe5cfe593e : ∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p] (h:∃i,p i), Peanlib.FinFindClean.find p h ∈ Peanlib.FinOptionFind.find (fun i=>decide (p i)) := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.memDecide certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4ffe5cfe593e
