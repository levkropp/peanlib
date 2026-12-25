import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1af4d5cbfe30 : ∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p] (h:∃i,p i), (Peanlib.FinOptionFind.find (fun i=>decide (p i))).get (Peanlib.FinOptionPredicate.isSomeDecide p h)=Peanlib.FinFindClean.find p h := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.getDecide certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1af4d5cbfe30
