import Replay
import FinTableSupport
import FinTupleIndex
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c387e81c389c : ∀ {α:Sort u} {m n:Nat} (xs:Fin m→α) (ys:Fin n→α) (i:Fin (m+n)), Peanlib.FinTupleIndex.appendCF xs ys i.rev=Peanlib.FinTupleIndex.appendCF (ys∘Fin.rev) (xs∘Fin.rev) (i.cast (Nat.add_comm m n)) := by
  intro α m n xs ys i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleIndex.appendRev certificate xs ys i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c387e81c389c
