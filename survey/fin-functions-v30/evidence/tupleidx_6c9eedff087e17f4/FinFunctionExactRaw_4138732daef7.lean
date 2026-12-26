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
theorem exact_4138732daef7 : type_of% @Fin.eq_self_or_eq_succAbove := by
  intro n p i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.holePartition certificate p i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4138732daef7
