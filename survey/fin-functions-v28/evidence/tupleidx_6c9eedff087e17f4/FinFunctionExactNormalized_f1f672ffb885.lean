import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f1f672ffb885 : ∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:α (Peanlib.FinTupleCons.zeroAt n)) (p:∀ i:Fin n,α i.succ), Peanlib.FinTupleCons.consCF x p (Peanlib.FinTupleCons.zeroAt n)=x := by
  intro n α x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleCons.consZero certificate x p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f1f672ffb885
