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
theorem exact_99d12763bdc9 : ∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n), Peanlib.PNatFind.find p h=Peanlib.PNatFind.oneCF ↔ p Peanlib.PNatFind.oneCF := by
  intro p inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.eqOne certificate p h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_99d12763bdc9
