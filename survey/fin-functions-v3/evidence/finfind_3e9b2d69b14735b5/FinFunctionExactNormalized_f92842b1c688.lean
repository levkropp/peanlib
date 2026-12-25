import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f92842b1c688 : ∀ {n:Nat} {i:Fin n} {p:Fin n→Bool} (h:p i=true), (Peanlib.FinOptionFind.find p).get (Peanlib.FinOptionPredicate.isSomeOfEqTrue p i h)=Peanlib.FinFindClean.find (fun i=>p i=true) ⟨i,h⟩ := by
  intro n i p h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.getOfEqTrue certificate p i h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f92842b1c688
