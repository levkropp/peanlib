import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import FinCycleIntervalClean
import FinCycleIntervalExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_49a4d3359763 : ∀ {n:Nat} {i j k:Fin n}, k.val < i.val→Peanlib.CycleIntervalCF.intervalApplyCF i j k=k := by
  intro n i j k h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.ofLt certificate h

theorem exact_3d0f5c6006f0 : ∀ {n:Nat} {i j k:Fin n}, j.val < k.val→Peanlib.CycleIntervalCF.intervalApplyCF i j k=k := by
  intro n i j k h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.ofGt certificate h

theorem exact_3ce6b7525925 : ∀ {n:Nat} {i j k:Fin n} (hik:i.val≤k.val) (hkj:k.val≤j.val) [nz:Peanlib.CycleRangeExact.CleanNZ n], Peanlib.CycleIntervalCF.intervalApplyCF i j k=if k=j then i else Fin.add k (Peanlib.CycleRangeExact.oneCF k) := by
  intro n i j k hik hkj nz
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.ofLeLe certificate hik hkj

theorem exact_1231bc8866e8 : ∀ {n:Nat} {i j k:Fin n} (hik:i.val≤k.val) (hkj:k.val < j.val) [nz:Peanlib.CycleRangeExact.CleanNZ n], Peanlib.CycleIntervalCF.intervalApplyCF i j k=Fin.add k (Peanlib.CycleRangeExact.oneCF k) := by
  intro n i j k hik hkj nz
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.ofGeLt certificate hik hkj

theorem exact_73c9cb53eedf : ∀ {n:Nat} {i j:Fin n} (hij:i.val≤j.val) [nz:Peanlib.CycleRangeExact.CleanNZ n], Peanlib.CycleIntervalCF.intervalApplyCF i j j=i := by
  intro n i j hij nz
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.ofLast certificate hij

theorem exact_1b9b50a75f88 : ∀ {n:Nat} {i j:Fin n}, i.val < j.val→Peanlib.CycleIntervalCF.intervalPermCF j i=Peanlib.CycleIntervalExact.idPermCF n := by
  intro n i j hij
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleIntervalExact.reversePerm certificate hij
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_49a4d3359763
#print axioms Peanlib.FinFunctionExact.exact_3d0f5c6006f0
#print axioms Peanlib.FinFunctionExact.exact_3ce6b7525925
#print axioms Peanlib.FinFunctionExact.exact_1231bc8866e8
#print axioms Peanlib.FinFunctionExact.exact_73c9cb53eedf
#print axioms Peanlib.FinFunctionExact.exact_1b9b50a75f88
