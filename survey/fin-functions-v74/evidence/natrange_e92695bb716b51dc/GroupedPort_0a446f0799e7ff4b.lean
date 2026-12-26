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
import LastBoundaryExact
import InitsTailsExact
import Forall2IndexExact
import Forall2MapExact
import Forall2FoldExact
import Mathlib.Data.List.Forall2
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7b1dc5314927 : type_of% @List.rel_mem := by
  intro α β R hr a b hab l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.memRel certificate R hr hab l r h

theorem exact_e967aa7b82f2 : type_of% @List.rel_append := by
  intro α β R l r h s t g
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.appendRel certificate R l r h s t g

theorem exact_1f48a5fb9645 : type_of% @List.rel_flatten := by
  intro α β R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.flattenRel certificate R l r h

theorem exact_5f80eb33ec0d : type_of% @List.rel_flatMap := by
  intro α β γ δ R S l r h f g hf
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.flatMapRel certificate R S l r h f g hf

theorem exact_28783a10cee8 : type_of% @List.rel_foldl := by
  intro α β γ δ R S f g hf x y hxy l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.foldLeft certificate R S f g hf x y hxy l r h

theorem exact_fe19f42bcd9d : type_of% @List.rel_foldr := by
  intro α β γ δ R S f g hf x y hxy l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.foldRight certificate R S f g hf x y hxy l r h

theorem exact_6b856d98e530 : type_of% @List.rel_filter := by
  intro α β R p q hpq l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.filterRel certificate R p q hpq l r h

theorem exact_74e5f22fd8f5 : type_of% @List.rel_filterMap := by
  intro α β γ δ R S f g hf l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.filterMapRel certificate R S f g hf l r h

theorem exact_ba7dd7b83462 : type_of% @List.sublistForall₂_iff := by
  intro α β R l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.sublistIff certificate R l r

theorem exact_c93608ed53d5 : type_of% @List.Sublist.sublistForall₂ := by
  intro α R l r h inst
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.sublistRefl certificate R l r h

theorem exact_230c247d5206 : type_of% @List.tail_sublistForall₂_self := by
  intro α R inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.tailSublist certificate R l

theorem exact_f58f1d472c60 : type_of% @List.sublistForall₂_map_left_iff := by
  intro α β γ R f l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.subMapLeft certificate R f l r

theorem exact_c8e9df8d8a90 : type_of% @List.sublistForall₂_map_right_iff := by
  intro α β γ R f l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2FoldExact.subMapRight certificate R f l r
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7b1dc5314927
#print axioms Peanlib.FinFunctionExact.exact_e967aa7b82f2
#print axioms Peanlib.FinFunctionExact.exact_1f48a5fb9645
#print axioms Peanlib.FinFunctionExact.exact_5f80eb33ec0d
#print axioms Peanlib.FinFunctionExact.exact_28783a10cee8
#print axioms Peanlib.FinFunctionExact.exact_fe19f42bcd9d
#print axioms Peanlib.FinFunctionExact.exact_6b856d98e530
#print axioms Peanlib.FinFunctionExact.exact_74e5f22fd8f5
#print axioms Peanlib.FinFunctionExact.exact_ba7dd7b83462
#print axioms Peanlib.FinFunctionExact.exact_c93608ed53d5
#print axioms Peanlib.FinFunctionExact.exact_230c247d5206
#print axioms Peanlib.FinFunctionExact.exact_f58f1d472c60
#print axioms Peanlib.FinFunctionExact.exact_c8e9df8d8a90
