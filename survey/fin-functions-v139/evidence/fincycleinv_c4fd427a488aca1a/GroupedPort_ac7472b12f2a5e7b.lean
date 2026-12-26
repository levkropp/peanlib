import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import FinCycleRangeInverse
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_56de7439120b : ∀ {n:Nat} [nz:Peanlib.CycleRangeExact.CleanNZ n] (i:Fin n), Peanlib.CycleRangeCF.cycleBackCF i (Peanlib.CycleRangeExact.zeroCF i)=i := by
  intro n nz i
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeInverse.inverseZero certificate i

theorem exact_2299f2f462ba : ∀ {n:Nat} (i:Fin (n+1)) (j:Fin n), Peanlib.CycleRangeCF.cycleBackCF i j.succ=Peanlib.CycleRangeExact.aboveCF i j := by
  intro n i j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeInverse.inverseSucc certificate i j

theorem exact_1aff5f77b8e3 : ∀ {n:Nat} (i j:Fin n), Peanlib.CycleRangeExact.aboveCF i.succ (Peanlib.CycleRangeCF.cycleFwdCF i j)=Peanlib.CycleRangeInverse.swapCF (Peanlib.CycleRangeExact.zeroCF i.succ) i.succ j.succ := by
  intro n i j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeInverse.afterAbove certificate i j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_56de7439120b
#print axioms Peanlib.FinFunctionExact.exact_2299f2f462ba
#print axioms Peanlib.FinFunctionExact.exact_1aff5f77b8e3
