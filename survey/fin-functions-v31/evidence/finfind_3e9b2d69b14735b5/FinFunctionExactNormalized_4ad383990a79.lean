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
theorem exact_4ad383990a79 : ∀ {p q:PNat→Prop} [inst:DecidablePred p] [inst2:DecidablePred q], (∀ n,q n→p n)→∀ {hp:∃ n,p n} {hq:∃ n,q n}, (Peanlib.PNatFind.find p hp).val≤(Peanlib.PNatFind.find q hq).val := by
  intro p q inst inst2 h hp hq
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.mono certificate p q h hp hq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4ad383990a79
