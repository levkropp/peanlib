import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import FinCycleIntervalClean
import FinCycleIntervalExact
import FinCycleOrbitClean
import FinCycleOrbitExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_83a6016bc180 : ∀ {n:Nat} {i:Fin n} [nz:Peanlib.CycleRangeExact.CleanNZ n], i≠Peanlib.CycleRangeExact.zeroCF i→Peanlib.CycleOrbitCF.isCycleCF (Peanlib.CycleOrbitCF.cyclePermCF i) := by
  intro n i nz h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleOrbitExact.rangeCycle certificate h

theorem exact_625aea20fc99 : ∀ {n:Nat} {i j:Fin n}, i.val < j.val→Peanlib.CycleOrbitCF.isCycleCF (Peanlib.CycleIntervalCF.intervalPermCF i j) := by
  intro n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleOrbitExact.intervalCycle certificate h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_83a6016bc180
#print axioms Peanlib.FinFunctionExact.exact_625aea20fc99
