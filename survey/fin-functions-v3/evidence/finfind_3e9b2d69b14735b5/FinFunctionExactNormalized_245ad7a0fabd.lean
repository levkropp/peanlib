import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_245ad7a0fabd : ∀ {n:Nat} {p:Fin n→Bool} (h:(Peanlib.FinOptionFind.find p).isSome), Peanlib.FinOptionFind.find p=some (Peanlib.FinFindClean.find (fun i=>p i=true) (Peanlib.FinOptionPredicate.existsOfIsSome p h)) := by
  intro n p h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.someOfIsSome certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_245ad7a0fabd
