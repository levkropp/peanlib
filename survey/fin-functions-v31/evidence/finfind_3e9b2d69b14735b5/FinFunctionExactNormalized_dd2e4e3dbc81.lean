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
theorem exact_dd2e4e3dbc81 : ∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n) (n:PNat), n.val<(Peanlib.PNatFind.find p h).val ↔ ∀ m:PNat,m.val≤n.val→¬p m := by
  intro p inst h n
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.ltFind certificate p h n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_dd2e4e3dbc81
