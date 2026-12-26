import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_159d0732ed01 : ∀ {n:Nat} {α:Fin (n+2)→Sort u} (x:α (Peanlib.FinTupleCons.zeroAt (n+1))) (p:∀ i:Fin (n+1),α i.succ), Peanlib.FinTupleCons.consCF x p (Fin.last (n+1))=p (Fin.last n) := by
  intro n α x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleCons.consLast certificate x p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_159d0732ed01
