import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9a6a959b0eb0 : type_of% @Fin.snoc_last := by
  intro n α x p
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.snocLast certificate p x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9a6a959b0eb0
