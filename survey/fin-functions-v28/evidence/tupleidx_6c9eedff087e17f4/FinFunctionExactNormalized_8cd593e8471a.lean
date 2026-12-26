import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8cd593e8471a : ∀ {n:Nat} {α:Fin (n+2)→Sort u} (x:α (Peanlib.FinTupleCons.zeroAt (n+1))) (p:∀ i:Fin (n+1),α i.succ), Peanlib.FinTupleCons.consCF x p (Peanlib.FinTupleCons.zeroAt n).succ=p (Peanlib.FinTupleCons.zeroAt n) := by
  intro n α x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleCons.consOne certificate x p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8cd593e8471a
