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
theorem exact_86804f104943 : type_of% @Fin.forall_iff_succAbove := by
  intro n P p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTuplePartitions.forallHole certificate P p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_86804f104943
