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
theorem exact_c84f0108ce4f : type_of% @Fin.exists_iff_succAbove := by
  intro n P p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.existsHole certificate P p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c84f0108ce4f
