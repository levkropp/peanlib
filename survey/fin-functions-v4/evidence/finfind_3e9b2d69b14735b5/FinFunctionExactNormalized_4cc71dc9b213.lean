import Replay
import FinTableSupport
import FinPredicateSupport
import FinSuffixFind
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4cc71dc9b213 : ∀ {n:Nat} {p:Fin (n+1)→Prop} [DecidablePred p] (h:∃i,p i), Peanlib.FinFindClean.find p h=if h0:p (Peanlib.FinSuffixFind.zero n) then Peanlib.FinSuffixFind.zero n else (Peanlib.FinFindClean.find (fun i=>p i.succ) (Peanlib.FinSuffixFind.tailExists p h h0)).succ := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuffixFind.eqDite certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4cc71dc9b213
