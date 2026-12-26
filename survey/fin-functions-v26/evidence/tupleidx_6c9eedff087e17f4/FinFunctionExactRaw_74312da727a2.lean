import Replay
import FinTableSupport
import FinTupleIndex
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_74312da727a2 : type_of% @Fin.contractNth_apply_of_gt := by
  intro n α j op g k h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleIndex.contractGt certificate j op g k h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_74312da727a2
