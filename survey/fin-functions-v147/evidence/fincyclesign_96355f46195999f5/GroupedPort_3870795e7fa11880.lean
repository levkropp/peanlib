import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import FinCycleRangeInverse
import FinCycleIntervalClean
import FinCycleIntervalExact
import FinCycleOrbitClean
import FinCycleOrbitExact
import FinRotateOrbitExact
import FinPermDecomposeClean
import FinPermDecomposeExact
import FinPermSignClean
import FinPermDecomposeFull
import FinPermDecomposeSign
import FinCycleSignExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_26f4b2cc90fe : ∀ n:Nat, Peanlib.FinPermSignCF.signCF (Peanlib.FinRotateOrbitExact.rotatePermCF n)=Peanlib.FinCycleSignExact.signPowCF (n-1) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCycleSignExact.rotateSign certificate n

theorem exact_a836b1f095e4 : ∀ {n:Nat} (i:Fin n), Peanlib.FinPermSignCF.signCF (Peanlib.CycleOrbitCF.cyclePermCF i)=Peanlib.FinCycleSignExact.signPowCF i.val := by
  intro n i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCycleSignExact.rangeSign certificate i

theorem exact_a0ae517ba2c5 : ∀ {n:Nat} {i j:Fin n}, i.val≤j.val→Peanlib.FinPermSignCF.signCF (Peanlib.CycleIntervalCF.intervalPermCF i j)=Peanlib.FinCycleSignExact.signPowCF (j.val-i.val) := by
  intro n i j hij
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCycleSignExact.intervalSign certificate i j

theorem exact_7cfcd54b08a9 : ∀ {n:Nat} {i:Fin n}, Peanlib.FinPermSignCF.signCF (Peanlib.CycleIntervalCF.intervalPermCF i i)=Peanlib.FinPermSignCF.unitOneCF := by
  intro n i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCycleSignExact.intervalSignEq certificate i

theorem exact_d34e595e28cb : ∀ {n:Nat} {i j:Fin n}, i.val≤j.val→Peanlib.FinPermSignCF.signCF (Peanlib.CycleIntervalCF.intervalPermCF j i)=Peanlib.FinPermSignCF.unitOneCF := by
  intro n i j hij
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCycleSignExact.intervalSignGe certificate hij
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_26f4b2cc90fe
#print axioms Peanlib.FinFunctionExact.exact_a836b1f095e4
#print axioms Peanlib.FinFunctionExact.exact_a0ae517ba2c5
#print axioms Peanlib.FinFunctionExact.exact_7cfcd54b08a9
#print axioms Peanlib.FinFunctionExact.exact_d34e595e28cb
