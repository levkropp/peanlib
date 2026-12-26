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
import Mathlib.Data.List.Forall2
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3e5c09a5e240 : type_of% @List.Forall₂.imp := by
  intro α β R S imp l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.relationImp certificate R S l r imp h

theorem exact_a78a125abe05 : type_of% @List.Forall₂.mp := by
  intro α β R S Q imp l r hq hr
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.relationMp certificate Q R S l r imp hq hr

theorem exact_5a8e18711fd4 : type_of% @List.Forall₂.flip := by
  intro α β R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.flipRel certificate R l r h

theorem exact_24e8e386ffa0 : type_of% @List.forall₂_same := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.sameIff certificate R l

theorem exact_f8a32757682d : type_of% @List.forall₂_refl := by
  intro α R inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.reflexive certificate R l

theorem exact_7f3e997c920a : type_of% @List.forall₂_nil_left_iff := by
  intro α β R r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.nilLeft certificate R r

theorem exact_f817681e71ca : type_of% @List.forall₂_nil_right_iff := by
  intro α β R l
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.nilRight certificate R l

theorem exact_9a4c2813d315 : type_of% @List.forall₂_cons_left_iff := by
  intro α β R a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.consLeft certificate R a l r

theorem exact_f26dc7fd6035 : type_of% @List.forall₂_cons_right_iff := by
  intro α β R b r l
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.consRight certificate R b r l

theorem exact_e524a29e704b : type_of% @List.forall₂_and_left := by
  intro α β R p l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.andLeft certificate R p l r

theorem exact_2fe61a988893 : type_of% @List.forall₂_map_left_iff := by
  intro α β γ R f l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.mapLeft certificate R f l r

theorem exact_5ab20c43f424 : type_of% @List.forall₂_map_right_iff := by
  intro α β γ R f l r
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.mapRight certificate R f l r

theorem exact_320ef86ce21e : type_of% @List.left_unique_forall₂' := by
  intro α β R hr l s r h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.leftUnique certificate R hr l s r h1 h2

theorem exact_d64c729318e5 : type_of% @Relator.LeftUnique.forall₂ := by
  intro α β R hr
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.leftLift certificate R hr

theorem exact_4bb2ccadd455 : type_of% @List.right_unique_forall₂' := by
  intro α β R hr l r s h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.rightUnique certificate R hr l r s h1 h2

theorem exact_59b556763119 : type_of% @Relator.RightUnique.forall₂ := by
  intro α β R hr
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.rightLift certificate R hr

theorem exact_0b638cdaab9f : type_of% @Relator.BiUnique.forall₂ := by
  intro α β R hr
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.biLift certificate R hr

theorem exact_0b58abd2be40 : type_of% @List.rel_map := by
  intro α β γ δ R S f g hf l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.Forall2MapExact.mapRel certificate R S f g hf l r h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_3e5c09a5e240
#print axioms Peanlib.FinFunctionExact.exact_a78a125abe05
#print axioms Peanlib.FinFunctionExact.exact_5a8e18711fd4
#print axioms Peanlib.FinFunctionExact.exact_24e8e386ffa0
#print axioms Peanlib.FinFunctionExact.exact_f8a32757682d
#print axioms Peanlib.FinFunctionExact.exact_7f3e997c920a
#print axioms Peanlib.FinFunctionExact.exact_f817681e71ca
#print axioms Peanlib.FinFunctionExact.exact_9a4c2813d315
#print axioms Peanlib.FinFunctionExact.exact_f26dc7fd6035
#print axioms Peanlib.FinFunctionExact.exact_e524a29e704b
#print axioms Peanlib.FinFunctionExact.exact_2fe61a988893
#print axioms Peanlib.FinFunctionExact.exact_5ab20c43f424
#print axioms Peanlib.FinFunctionExact.exact_320ef86ce21e
#print axioms Peanlib.FinFunctionExact.exact_d64c729318e5
#print axioms Peanlib.FinFunctionExact.exact_4bb2ccadd455
#print axioms Peanlib.FinFunctionExact.exact_59b556763119
#print axioms Peanlib.FinFunctionExact.exact_0b638cdaab9f
#print axioms Peanlib.FinFunctionExact.exact_0b58abd2be40
