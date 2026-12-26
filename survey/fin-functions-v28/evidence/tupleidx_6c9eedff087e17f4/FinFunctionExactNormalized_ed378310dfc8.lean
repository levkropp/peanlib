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
theorem exact_ed378310dfc8 : ∀ {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)), @Fin.snoc n (fun _=>α) f a i.rev=@Peanlib.FinTupleCons.consCF n (fun _=>α) a (f∘Fin.rev) i := by
  intro α n a f i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleReverse.snocReverse certificate a f i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_ed378310dfc8
