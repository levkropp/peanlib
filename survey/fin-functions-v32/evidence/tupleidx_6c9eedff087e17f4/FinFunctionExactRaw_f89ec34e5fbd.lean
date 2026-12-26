import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import FinTupleSnocInjective
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f89ec34e5fbd : type_of% @Fin.snoc_injective_of_injective := by
  intro n α x0 x hx h0
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleSnocInjective.snocInjective certificate x0 x hx h0
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f89ec34e5fbd
