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
theorem exact_cc0e12ce516b : ∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n), 1<(Peanlib.PNatFind.find p h).val ↔ ¬p Peanlib.PNatFind.oneCF := by
  intro p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.oneLt certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cc0e12ce516b
