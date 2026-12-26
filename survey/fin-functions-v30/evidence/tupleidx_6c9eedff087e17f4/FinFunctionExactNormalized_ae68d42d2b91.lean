import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ae68d42d2b91 : ∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:∀ i:Fin n,α i.succ), Function.Injective (fun a=>Peanlib.FinTupleCons.consCF a x) := by
  intro n α x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.consLeft certificate x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_ae68d42d2b91
