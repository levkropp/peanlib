import Replay
import FinTableSupport
import FinPredicateSupport
import FinSuffixFind
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d71c5372624f : ∀ {n:Nat} {p:Fin (n+1)→Prop} [DecidablePred p] (h:∃i,p i), ∀ (h0:¬p (Peanlib.FinSuffixFind.zero n)), Peanlib.FinFindClean.find p h=(Peanlib.FinFindClean.find (fun i=>p i.succ) (Peanlib.FinSuffixFind.tailExists p h h0)).succ := by
  intro n p inst h h0
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuffixFind.notZero certificate p h h0
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d71c5372624f
