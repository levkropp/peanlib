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
import FinPermSignClean
import FinPermDecomposeFull
import FinPermDecomposeSign
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9b971cef4a01 : ∀ {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)), Peanlib.FinPermSignCF.signCF (Peanlib.FinPermDecomposeFull.decompPermCF p e)=Peanlib.FinPermDecomposeSign.unitMulCF (if p=Peanlib.FinPermDecomposeCF.zeroAtCF n then Peanlib.FinPermSignCF.unitOneCF else Peanlib.FinPermSignCF.unitNegCF Peanlib.FinPermSignCF.unitOneCF) (Peanlib.FinPermSignCF.signCF e) := by
  intro n p e
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPermDecomposeSign.decomposeSign certificate p e
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9b971cef4a01
