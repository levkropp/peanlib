import Replay
import FinTableSupport
import ListChooseShape
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_73220a9ee59a : type_of% @List.length_sublistsLen := by
  intro α k l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListChooseShape.sublistsLenLength certificate l k
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_73220a9ee59a
