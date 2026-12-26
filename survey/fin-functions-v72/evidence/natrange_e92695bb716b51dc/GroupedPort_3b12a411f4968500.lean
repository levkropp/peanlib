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
import Mathlib.Data.List.Forall2
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5b8bf8f044f1 : type_of% @List.Forall₂.length_eq := by
  intro α β R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.lengthEq certificate h

theorem exact_a4f8e64b224f : type_of% @List.Forall₂.get := by
  intro α β R l r h i hl hr
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.getRelation certificate h i hl hr

theorem exact_2a3238d9d34f : type_of% @List.forall₂_of_length_eq_of_get := by
  intro α β R l r h g
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.fromGet certificate R l r h g

theorem exact_1ca840d0ddf3 : type_of% @List.forall₂_iff_get := by
  intro α β R l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.getIff certificate R l r

theorem exact_bc6b632dc078 : type_of% @List.forall₂_zip := by
  intro α β R l r h a b hm
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.zipRelationPA certificate h hm

theorem exact_e22445a46710 : type_of% @List.forall₂_iff_zip := by
  intro α β R l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.zipIff certificate R l r

theorem exact_997f46153f0f : type_of% @List.forall₂_take := by
  intro α β R n l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.takeRelation certificate l r h n

theorem exact_247af67a8322 : type_of% @List.forall₂_drop := by
  intro α β R n l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.dropRelation certificate l r h n

theorem exact_241655211b6e : type_of% @List.forall₂_take_append := by
  intro α β R l r s h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.takeAppend certificate R l r s h

theorem exact_c9639e1f4713 : type_of% @List.forall₂_drop_append := by
  intro α β R l r s h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.dropAppend certificate R l r s h

theorem exact_beb96b7adf61 : type_of% @List.rel_reverse := by
  intro α β R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.reverseRelation certificate R l r h

theorem exact_a2cafa97f8fa : type_of% @List.forall₂_reverse_iff := by
  intro α β R l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2IndexExact.reverseIff certificate R l r
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5b8bf8f044f1
#print axioms Peanlib.FinFunctionExact.exact_a4f8e64b224f
#print axioms Peanlib.FinFunctionExact.exact_2a3238d9d34f
#print axioms Peanlib.FinFunctionExact.exact_1ca840d0ddf3
#print axioms Peanlib.FinFunctionExact.exact_bc6b632dc078
#print axioms Peanlib.FinFunctionExact.exact_e22445a46710
#print axioms Peanlib.FinFunctionExact.exact_997f46153f0f
#print axioms Peanlib.FinFunctionExact.exact_247af67a8322
#print axioms Peanlib.FinFunctionExact.exact_241655211b6e
#print axioms Peanlib.FinFunctionExact.exact_c9639e1f4713
#print axioms Peanlib.FinFunctionExact.exact_beb96b7adf61
#print axioms Peanlib.FinFunctionExact.exact_a2cafa97f8fa
