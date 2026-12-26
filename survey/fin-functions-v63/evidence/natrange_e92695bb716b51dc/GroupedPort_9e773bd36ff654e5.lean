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
import LastBoundaryExact
import InitsTailsExact
import PrefixExact
import PrefixRelationsExact
import PrefixOrderExact
import SliceSublistExact
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_15aa324855a9 : type_of% @List.instIsPartialOrderIsPrefix := by
  intro α
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixOrderExact.prefixOrder certificate

theorem exact_064d42f0f027 : type_of% @List.instIsPartialOrderIsSuffix := by
  intro α
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixOrderExact.suffixOrder certificate

theorem exact_ec9a2221f54b : type_of% @List.instIsPartialOrderIsInfix := by
  intro α
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixOrderExact.infixOrder certificate

theorem exact_a508bb9a6135 : type_of% @List.dropSlice_eq := by
  intro α l n m
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.sliceEq certificate l n m

theorem exact_51aa1789fb8e : type_of% @List.dropSlice_sublist := by
  intro α n m l
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.sliceSublist certificate n m l

theorem exact_3caadd126460 : type_of% @List.dropSlice_subset := by
  intro α n m l
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.sliceSubset certificate n m l

theorem exact_1433fc10085d : type_of% @List.mem_of_mem_dropSlice := by
  intro α n m l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.sliceMem certificate n m l a h

theorem exact_f86d4c52c7c5 : type_of% @List.tail_subset := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.tailSubset certificate l

theorem exact_dca28df60c2a : type_of% @List.mem_of_mem_dropLast := by
  intro α l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.dropLastMem certificate l a h

theorem exact_7a87ad7454eb : type_of% @List.drop_take_append_drop := by
  intro α l m n
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.dropTakeAppend certificate l m n

theorem exact_4348036312fb : type_of% @List.drop_take_append_drop' := by
  intro α l m n
  have certificate := Replay.exportedNegative
  exact Peanlib.SliceSublistExact.dropTakeAppendFlip certificate l m n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_15aa324855a9
#print axioms Peanlib.FinFunctionExact.exact_064d42f0f027
#print axioms Peanlib.FinFunctionExact.exact_ec9a2221f54b
#print axioms Peanlib.FinFunctionExact.exact_a508bb9a6135
#print axioms Peanlib.FinFunctionExact.exact_51aa1789fb8e
#print axioms Peanlib.FinFunctionExact.exact_3caadd126460
#print axioms Peanlib.FinFunctionExact.exact_1433fc10085d
#print axioms Peanlib.FinFunctionExact.exact_f86d4c52c7c5
#print axioms Peanlib.FinFunctionExact.exact_dca28df60c2a
#print axioms Peanlib.FinFunctionExact.exact_7a87ad7454eb
#print axioms Peanlib.FinFunctionExact.exact_4348036312fb
