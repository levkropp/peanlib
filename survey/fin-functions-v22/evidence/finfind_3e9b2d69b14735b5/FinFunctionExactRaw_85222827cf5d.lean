import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListFirstShape
import ListIndexShape
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_85222827cf5d : type_of% @List.idxOf_append_of_mem := by
  intro α l r inst lawful a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIndexShape.idxAppendMem certificate l r a h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_85222827cf5d
