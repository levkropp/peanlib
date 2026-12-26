import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_73b856f4bc4c : ∀ {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin n), Peanlib.FinTupleInsert.insertCF i x p (i.succAbove j)=p j := by
  intro n α i x p j
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.insertSuccAbove certificate i x p j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_73b856f4bc4c
