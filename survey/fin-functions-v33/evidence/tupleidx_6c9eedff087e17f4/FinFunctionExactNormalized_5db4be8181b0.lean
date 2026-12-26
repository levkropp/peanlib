import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import FinTupleInjective
import FinTupleOrder
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5db4be8181b0 : ∀ {n:Nat} {α:Fin (n+1)→Type u} [inst:∀ i,Preorder (α i)] {x:α (Peanlib.FinTupleCons.zeroAt n)} {q:∀ i,α i} {p:∀ i:Fin n,α i.succ}, (∀ i,Peanlib.FinTupleCons.consCF x p i≤q i) ↔ x≤q (Peanlib.FinTupleCons.zeroAt n) ∧ ∀ j:Fin n,p j≤q j.succ := by
  intro n α inst x q p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleOrder.consLe certificate x q p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5db4be8181b0
