import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_954f0232116a : ∀ {n:Nat} {α:Fin (n+1)→Sort u} {i j:Fin (n+1)} (h:j<i) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)), Peanlib.FinTupleInsert.insertCF i x p j=(Peanlib.FinTupleInsert.belowEq i j h) ▸ p (Peanlib.FinTupleInsert.belowIndex i j h) := by
  intro n α i j h x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.insertBelow certificate i j h x p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_954f0232116a
