import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b26fe5a09b22 : ∀ {n:Nat} {p:Fin n→Bool}, Peanlib.FinOptionFind.find p=@dite (Option (Fin n)) (∃i,p i=true) (Peanlib.FinDecision.existsFin (fun i=>p i=true)) (fun h=>some (Peanlib.FinFindClean.find (fun i=>p i=true) h)) (fun _=>none) := by
  intro n p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.eqDite certificate p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b26fe5a09b22
