import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bb5dc644795a : type_of% @Fin.snoc_castSucc := by
  intro n α x p i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsert.snocCastSucc certificate p x i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_bb5dc644795a
