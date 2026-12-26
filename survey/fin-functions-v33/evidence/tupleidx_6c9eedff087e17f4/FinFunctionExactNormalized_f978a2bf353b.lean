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
theorem exact_f978a2bf353b : ∀ {n:Nat} {α:Fin (n+1)→Type u} [inst:∀ i,Preorder (α i)] {i:Fin (n+1)} {x:α i} {p:∀ j,α (i.succAbove j)} {q:∀ j,α j}, (∀ j,q j≤Peanlib.FinTupleInsert.insertCF i x p j) ↔ q i≤x ∧ ∀ j,q (i.succAbove j)≤p j := by
  intro n α inst i x p q
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleOrder.leInsert certificate i x p q
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f978a2bf353b
