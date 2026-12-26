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
theorem exact_cfc6eaf15ba9 : ∀ {n:Nat} {α:Fin (n+1)→Type u} [inst:∀ i,Preorder (α i)] {x:α (Peanlib.FinTupleCons.zeroAt n)} {q:∀ i,α i} {p:∀ i:Fin n,α i.succ}, (∀ i,q i≤Peanlib.FinTupleCons.consCF x p i) ↔ q (Peanlib.FinTupleCons.zeroAt n)≤x ∧ ∀ j:Fin n,q j.succ≤p j := by
  intro n α inst x q p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleOrder.leCons certificate x q p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cfc6eaf15ba9
