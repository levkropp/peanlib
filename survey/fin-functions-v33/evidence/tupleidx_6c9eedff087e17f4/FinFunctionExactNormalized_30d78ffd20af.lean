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
theorem exact_30d78ffd20af : ∀ {n:Nat} {α:Fin (n+1)→Type u} [inst:∀ i,Preorder (α i)] {x0 y0:α (Peanlib.FinTupleCons.zeroAt n)} {x y:∀ i:Fin n,α i.succ}, (∀ i,Peanlib.FinTupleCons.consCF x0 x i≤Peanlib.FinTupleCons.consCF y0 y i) ↔ x0≤y0 ∧ ∀ j:Fin n,x j≤y j := by
  intro n α inst x0 y0 x y
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleOrder.consLeCons certificate x0 y0 x y
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_30d78ffd20af
