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
import PrefixExact
import PrefixRelationsExact
import Mathlib.Data.List.Infix
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_177230311a2b : type_of% @List.IsPrefix.flatten := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.prefixFlatten certificate l r h

theorem exact_3adcf4a6373f : type_of% @List.IsPrefix.flatMap := by
  intro α β l r h f
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.prefixFlatMap certificate l r h f

theorem exact_e51eb1b07a5b : type_of% @List.IsPrefix.nodup := by
  intro α l r h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.prefixNodup certificate l r h hn

theorem exact_762ed0704613 : type_of% @List.IsSuffix.flatten := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.suffixFlatten certificate l r h

theorem exact_aba648e80eff : type_of% @List.IsSuffix.flatMap := by
  intro α β l r h f
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.suffixFlatMap certificate l r h f

theorem exact_e812893b4b4d : type_of% @List.IsSuffix.nodup := by
  intro α l r h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.suffixNodup certificate l r h hn

theorem exact_d0ea79a65a3d : type_of% @List.IsInfix.flatten := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.infixFlatten certificate l r h

theorem exact_81b4cbc16c0d : type_of% @List.IsInfix.flatMap := by
  intro α β l r h f
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.infixFlatMap certificate l r h f

theorem exact_3f4cd13e42e4 : type_of% @List.IsInfix.nodup := by
  intro α l r h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.infixNodup certificate l r h hn

theorem exact_89792f2a21f2 : type_of% @List.IsPrefix.reduceOption := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.prefixReduce certificate l r h

theorem exact_553b2a6cdcfa : type_of% @List.infix_antisymm := by
  intro α l r h g
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixRelationsExact.infixAnti certificate l r h g
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_177230311a2b
#print axioms Peanlib.FinFunctionExact.exact_3adcf4a6373f
#print axioms Peanlib.FinFunctionExact.exact_e51eb1b07a5b
#print axioms Peanlib.FinFunctionExact.exact_762ed0704613
#print axioms Peanlib.FinFunctionExact.exact_aba648e80eff
#print axioms Peanlib.FinFunctionExact.exact_e812893b4b4d
#print axioms Peanlib.FinFunctionExact.exact_d0ea79a65a3d
#print axioms Peanlib.FinFunctionExact.exact_81b4cbc16c0d
#print axioms Peanlib.FinFunctionExact.exact_3f4cd13e42e4
#print axioms Peanlib.FinFunctionExact.exact_89792f2a21f2
#print axioms Peanlib.FinFunctionExact.exact_553b2a6cdcfa
