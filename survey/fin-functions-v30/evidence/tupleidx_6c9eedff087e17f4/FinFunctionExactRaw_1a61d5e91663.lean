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
theorem exact_1a61d5e91663 : type_of% @Fin.snoc_right_injective := by
  intro n α x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.snocRight certificate x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1a61d5e91663
