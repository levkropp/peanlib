import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import FinNatFind
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_31850e24d7be : ∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p] (h:∃ i,p i), (Peanlib.FinFindClean.find p h).val=Peanlib.NatFindClean.find (Peanlib.FinNatFind.bounded p) (Peanlib.FinNatFind.boundedExists p h) := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinNatFind.valFind certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_31850e24d7be
