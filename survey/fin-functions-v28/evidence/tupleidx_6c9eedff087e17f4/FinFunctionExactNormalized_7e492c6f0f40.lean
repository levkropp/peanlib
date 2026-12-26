import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTupleReverse
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7e492c6f0f40 : ∀ {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)), @Peanlib.FinTupleCons.consCF n (fun _=>α) a f i.rev=@Fin.snoc n (fun _=>α) (f∘Fin.rev) a i := by
  intro α n a f i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleReverse.consReverse certificate a f i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e492c6f0f40
