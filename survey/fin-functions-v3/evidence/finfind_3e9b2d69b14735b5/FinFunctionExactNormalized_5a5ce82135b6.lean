import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5a5ce82135b6 : ∀ {n:Nat} {p:Fin n→Bool} (h:∃i,p i=true), Peanlib.FinOptionFind.find p=some (Peanlib.FinFindClean.find (fun i=>p i=true) h) := by
  intro n p h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.eqSomeOfExists certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5a5ce82135b6
