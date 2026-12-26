import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import PNatFind
import Mathlib.Data.PNat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b9a8caf8d345 : ∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n) {m:PNat}, Peanlib.PNatFind.find p h=m ↔ p m ∧ ∀ n:PNat,n.val<m.val→¬p n := by
  intro p inst h m
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.eqIff certificate p h m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b9a8caf8d345
