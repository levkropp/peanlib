import Replay
import FinTableSupport
import FinPredicateSupport
import FinSuffixFind
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8d693be965d1 : ∀ {m n:Nat} {p:Fin (m+n)→Prop} [DecidablePred p] {h:∃i,p i} (hm:m≤(Peanlib.FinFindClean.find p h).val), Peanlib.FinFindClean.find p h=(Peanlib.FinFindClean.find (fun i=>p (i.natAdd m)) (Peanlib.FinSuffixFind.offsetExists p h (Peanlib.FinFindClean.findSpec p h) hm)).natAdd m := by
  intro m n p inst h hm
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuffixFind.offset certificate p h hm
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8d693be965d1
