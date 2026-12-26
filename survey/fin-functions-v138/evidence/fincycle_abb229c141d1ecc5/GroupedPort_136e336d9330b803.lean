import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7882c253f748 : ∀ {n:Nat} {i j:Fin n}, i.val < j.val → Peanlib.CycleRangeCF.cycleFwdCF i j=j := by
  intro n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.gt certificate h

theorem exact_183b3e6481fd : ∀ {n:Nat} {i j:Fin n} [nz:Peanlib.CycleRangeExact.CleanNZ n], i.val ≤ j.val → Peanlib.CycleRangeCF.cycleFwdCF j i=if i=j then Peanlib.CycleRangeExact.zeroCF i else Fin.add i (Peanlib.CycleRangeExact.oneCF i) := by
  intro n i j nz h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.le certificate h

theorem exact_be179790be4a : ∀ {n:Nat} {i j:Fin n}, i.val ≤ j.val → (Peanlib.CycleRangeCF.cycleFwdCF j i).val=if i=j then 0 else i.val+1 := by
  intro n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.coeLe certificate h

theorem exact_6c84ae13d0af : ∀ {n:Nat} {i j:Fin n} [nz:Peanlib.CycleRangeExact.CleanNZ n], i.val < j.val → Peanlib.CycleRangeCF.cycleFwdCF j i=Fin.add i (Peanlib.CycleRangeExact.oneCF i) := by
  intro n i j nz h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.lt certificate h

theorem exact_fa43186d19f6 : ∀ {n:Nat} {i j:Fin n}, i.val < j.val → (Peanlib.CycleRangeCF.cycleFwdCF j i).val=i.val+1 := by
  intro n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.coeLt certificate h

theorem exact_bae6e61469a0 : ∀ {n:Nat} {i j:Fin n} [nz:Peanlib.CycleRangeExact.CleanNZ n], i=j → Peanlib.CycleRangeCF.cycleFwdCF j i=Peanlib.CycleRangeExact.zeroCF i := by
  intro n i j nz h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.eqCase certificate h

theorem exact_2343e5abe96c : ∀ {n:Nat} [nz:Peanlib.CycleRangeExact.CleanNZ n] (i:Fin n), Peanlib.CycleRangeCF.cycleFwdCF i i=Peanlib.CycleRangeExact.zeroCF i := by
  intro n nz i
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.self certificate i

theorem exact_04713201cccc : ∀ {n:Nat} [nz:Peanlib.CycleRangeExact.CleanNZ n] (i j:Fin n), Peanlib.CycleRangeCF.cycleFwdCF i j=if j.val < i.val then Fin.add j (Peanlib.CycleRangeExact.oneCF j) else if j=i then Peanlib.CycleRangeExact.zeroCF j else j := by
  intro n nz i j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.applyCases certificate i j

theorem exact_4c7c035db2cf : ∀ {n:Nat} (i:Fin (n+1)) (j:Fin n), Peanlib.CycleRangeCF.cycleFwdCF i (Peanlib.CycleRangeExact.aboveCF i j)=j.succ := by
  intro n i j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeExact.above certificate i j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7882c253f748
#print axioms Peanlib.FinFunctionExact.exact_183b3e6481fd
#print axioms Peanlib.FinFunctionExact.exact_be179790be4a
#print axioms Peanlib.FinFunctionExact.exact_6c84ae13d0af
#print axioms Peanlib.FinFunctionExact.exact_fa43186d19f6
#print axioms Peanlib.FinFunctionExact.exact_bae6e61469a0
#print axioms Peanlib.FinFunctionExact.exact_2343e5abe96c
#print axioms Peanlib.FinFunctionExact.exact_04713201cccc
#print axioms Peanlib.FinFunctionExact.exact_4c7c035db2cf
