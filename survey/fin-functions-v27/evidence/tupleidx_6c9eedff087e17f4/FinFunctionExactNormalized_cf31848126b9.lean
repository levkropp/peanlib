import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cf31848126b9 : ∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:α (Fin.last n)) (p:∀ i:Fin n,α i.castSucc) [NeZero n], Fin.snoc p x (Peanlib.FinTupleInsert.zeroCF n).castSucc=p (Peanlib.FinTupleInsert.zeroCF n) := by
  intro n α x p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.snocZero certificate p x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cf31848126b9
