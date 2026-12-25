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
theorem exact_996f2e23a5fc : ∀ {n:Nat} {p:Nat→Prop} [DecidablePred p] (h:∃k,k<n ∧ p k), Peanlib.NatFindClean.find p (Peanlib.FinNatFind.natExists p h)=(Peanlib.FinFindClean.find (fun i:Fin n=>p i.val) (Peanlib.FinNatFind.finExists p h)).val := by
  intro n p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinNatFind.natLt certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_996f2e23a5fc
