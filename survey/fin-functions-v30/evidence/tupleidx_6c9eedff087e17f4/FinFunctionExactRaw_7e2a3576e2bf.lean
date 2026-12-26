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
theorem exact_7e2a3576e2bf : type_of% @Fin.forall_iff_castSucc := by
  intro n P
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.forallLast certificate P
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e2a3576e2bf
