import Replay
import FinTableSupport
import FinTupleIndex
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2ed007cfe480 : ∀ {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin n), Peanlib.FinTupleIndex.appendCF f g (Fin.natAdd m i)=g i := by
  intro m n α f g i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleIndex.appendRight certificate f g i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2ed007cfe480
