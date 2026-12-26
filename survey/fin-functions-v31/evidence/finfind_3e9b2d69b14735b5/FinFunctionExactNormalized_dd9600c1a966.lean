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
theorem exact_dd9600c1a966 : ∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n) (h2:∃ n,p (Peanlib.PNatFind.succCF n)), ¬p Peanlib.PNatFind.oneCF→Peanlib.PNatFind.find p h=Peanlib.PNatFind.succCF (Peanlib.PNatFind.find (fun n=>p (Peanlib.PNatFind.succCF n)) h2) := by
  intro p inst h h2 h1
  have certificate := Replay.exportedNegative
  exact Peanlib.PNatFind.compSucc certificate p h h2 h1
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_dd9600c1a966
