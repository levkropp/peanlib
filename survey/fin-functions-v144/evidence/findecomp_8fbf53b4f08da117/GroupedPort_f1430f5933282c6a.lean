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
import FinPermDecomposeClean
import FinPermDecomposeExact
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6da16c107a08 : ∀ {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)), Peanlib.FinPermDecomposeCF.decompFwdCF p e (Peanlib.FinPermDecomposeCF.zeroAtCF n)=p := by
  intro n p e
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPermDecomposeExact.atZero certificate p e

theorem exact_cbbfdf612a9f : ∀ {n:Nat} (e:Equiv.Perm (Fin n)) (p:Fin (n+1)) (x:Fin n), Peanlib.FinPermDecomposeCF.decompFwdCF p e x.succ=Peanlib.CycleRangeInverse.swapCF (Peanlib.FinPermDecomposeCF.zeroAtCF n) p (e.toFun x).succ := by
  intro n e p x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPermDecomposeExact.atSucc certificate e p x

theorem exact_967852e8c4b9 : ∀ {n:Nat} (e:Equiv.Perm (Fin (n+1))) (p:Fin (n+2)), Peanlib.FinPermDecomposeCF.decompFwdCF p e (Peanlib.CycleRangeExact.oneCF p)=Peanlib.CycleRangeInverse.swapCF (Peanlib.FinPermDecomposeCF.zeroAtCF (n+1)) p (e.toFun (Peanlib.FinPermDecomposeCF.zeroAtCF n)).succ := by
  intro n e p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPermDecomposeExact.atOne certificate e p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6da16c107a08
#print axioms Peanlib.FinFunctionExact.exact_cbbfdf612a9f
#print axioms Peanlib.FinFunctionExact.exact_967852e8c4b9
