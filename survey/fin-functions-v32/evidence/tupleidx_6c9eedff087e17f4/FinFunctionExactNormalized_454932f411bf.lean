import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import FinTupleInjective
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_454932f411bf : ∀ {m n:Nat} {α:Sort u} {f:Fin m→α} {g:Fin n→α}, Function.Injective (Peanlib.FinTupleIndex.appendCF f g) ↔ Function.Injective f ∧ Function.Injective g ∧ ∀ i j,f i≠g j := by
  intro m n α f g
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInjective.appendInjective certificate f g
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_454932f411bf
