import Replay
import FinTableSupport
import FinTupleIndex
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_edfab9014398 : ∀ {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin m), Peanlib.FinTupleIndex.appendCF f g (Fin.castAdd n i)=f i := by
  intro m n α f g i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleIndex.appendLeft certificate f g i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_edfab9014398
