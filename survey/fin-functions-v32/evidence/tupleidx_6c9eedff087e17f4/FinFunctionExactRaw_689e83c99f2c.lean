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
theorem exact_689e83c99f2c : type_of% @Fin.snoc_injective_iff := by
  intro n α x0 x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleSnocInjective.snocInjectiveIff certificate x0 x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_689e83c99f2c
