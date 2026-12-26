import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6d639edbbba6 : type_of% @Fin.snoc_castAdd := by
  intro m n α f a i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.snocCastAdd certificate f a i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6d639edbbba6
