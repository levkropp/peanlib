import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5696b30f47cd : ∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:α (Peanlib.FinTupleCons.zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin n), Peanlib.FinTupleCons.consCF x p i.succ=p i := by
  intro n α x p i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleCons.consSucc certificate x p i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5696b30f47cd
