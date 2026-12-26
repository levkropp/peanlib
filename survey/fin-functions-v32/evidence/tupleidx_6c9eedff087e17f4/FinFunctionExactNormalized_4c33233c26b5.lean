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
theorem exact_4c33233c26b5 : ∀ {n:Nat} {α:Type u} {x0:α} {x:Fin n→α}, (¬∃ i,x i=x0)→Function.Injective x→Function.Injective (@Peanlib.FinTupleCons.consCF n (fun _=>α) x0 x) := by
  intro n α x0 x h0 hx
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInjective.consInjective certificate x0 x h0 hx
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4c33233c26b5
