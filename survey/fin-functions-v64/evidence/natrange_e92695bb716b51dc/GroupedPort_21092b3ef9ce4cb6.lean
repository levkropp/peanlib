import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import NatRangeSubperm
import ReplicateExact
import RevzipExact
import TakeBoundaryExact
import ListLengthExact
import InitsTailsExact
import InitsTailsRelations
import SublistsLenExact
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_eb00b5b06d5f : type_of% @List.mem_sublistsLen := by
  intro α n l s
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.memLen certificate l s n

theorem exact_0a15c895194f : type_of% @List.mem_sublistsLen_self := by
  intro α l s h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.memSelf certificate l s h

theorem exact_95389e0ade2b : type_of% @List.sublistsLen_of_length_lt := by
  intro α n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.noLong certificate l n h

theorem exact_1756ecd72444 : type_of% @List.sublistsLen_length := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.lenFull certificate l

theorem exact_b8ed7b6e7426 : type_of% @List.sublistsLen_succ_nil := by
  intro α n
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.succNil certificate n

theorem exact_cd247ced70e3 : type_of% @List.sublistsLen_sublist_of_sublist := by
  intro α n l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.lenSublist certificate n h

theorem exact_05e6eeaa492c : type_of% @List.sublistsLen_one := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsLenExact.lenOne certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_eb00b5b06d5f
#print axioms Peanlib.FinFunctionExact.exact_0a15c895194f
#print axioms Peanlib.FinFunctionExact.exact_95389e0ade2b
#print axioms Peanlib.FinFunctionExact.exact_1756ecd72444
#print axioms Peanlib.FinFunctionExact.exact_b8ed7b6e7426
#print axioms Peanlib.FinFunctionExact.exact_cd247ced70e3
#print axioms Peanlib.FinFunctionExact.exact_05e6eeaa492c
