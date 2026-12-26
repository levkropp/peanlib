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
theorem exact_9726a403559e : ∀ {n:Nat} {α:Type u} {x0:α} {x:Fin n→α}, Function.Injective (@Peanlib.FinTupleCons.consCF n (fun _=>α) x0 x)↔(¬∃ i,x i=x0) ∧ Function.Injective x := by
  intro n α x0 x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInjective.consInjectiveIff certificate x0 x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9726a403559e
