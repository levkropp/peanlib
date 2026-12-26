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
import FinRotateOrbitExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7e7f6880d871 : ∀ {n:Nat}, Peanlib.CycleOrbitCF.isCycleCF (Peanlib.FinRotateOrbitExact.rotatePermCF (n+2)) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinRotateOrbitExact.rotateCycle certificate n

theorem exact_bc66896b61f0 : ∀ {n:Nat}, 2≤n→Peanlib.CycleOrbitCF.isCycleCF (Peanlib.FinRotateOrbitExact.rotatePermCF n) := by
  intro n h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinRotateOrbitExact.rotateCycleLe certificate h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e7f6880d871
#print axioms Peanlib.FinFunctionExact.exact_bc66896b61f0
