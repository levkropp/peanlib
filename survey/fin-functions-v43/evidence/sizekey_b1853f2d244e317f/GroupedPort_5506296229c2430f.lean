import Replay
import FinTableBase
import FinTableSupport
import ListSizeKey
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_66ba13528c6a : type_of% @List.sizeOf_cons_le_sizeOf_cons := by
  intro α d l r a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSizeKey.consMono certificate a l r h

theorem exact_9efef4418884 : type_of% @List.sizeOf_kerase := by
  intro α β d size a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSizeKey.keyEraseSize certificate a l

theorem exact_6e4b5604749a : type_of% @List.sizeOf_dedupKeys := by
  intro α β d size l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSizeKey.dedupSize certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_66ba13528c6a
#print axioms Peanlib.FinFunctionExact.exact_9efef4418884
#print axioms Peanlib.FinFunctionExact.exact_6e4b5604749a
