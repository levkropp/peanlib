import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import NatTotientNeZeroExact
import Mathlib.Data.Nat.Totient
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_99e6c485db1d : ∀ {n:Nat} [inst:Peanlib.NatTotientNeZeroExact.NZ n], Peanlib.NatTotientNeZeroExact.NZ (Peanlib.Compare.phiNat n) := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.NatTotientNeZeroExact.nezero certificate inst
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_99e6c485db1d
