import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import NatPeriodicCount
import Mathlib.Data.Nat.Periodic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_84b3c6564035 : ∀ (n a:Nat) (p:Nat→Prop) [DecidablePred p], (∀ i,p (i+a)=p i)→Peanlib.NatPeriodicCount.intervalCount p n (n+a-n)=Nat.count p a := by
  intro n a p inst pp
  have certificate := Replay.exportedNegative
  exact Peanlib.NatPeriodicCount.intervalPeriod certificate p n a pp
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_84b3c6564035
