import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1c7342539777 : ∀ {n:Nat} {α:Fin (n+1)→Sort u} {i j:Fin (n+1)} (h:i<j) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)), Peanlib.FinTupleInsert.insertCF i x p j=(Peanlib.FinTupleInsert.aboveEq i j h) ▸ p (Peanlib.FinTupleInsert.aboveIndex i j h) := by
  intro n α i j h x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.insertAbove certificate i j h x p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1c7342539777
