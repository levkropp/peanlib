import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import DestutterExact
import Mathlib.Data.List.Destutter
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_45f8aa4c1582 : ∀ {α:Type u} {R:α→α→Prop} [DecidableRel R] {b:α} [IsTrans α (Peanlib.DestutterExact.NegRel R)] {a:α} {l:List α}, ¬R b a → (l.destutter' R b).length≤(l.destutter' R a).length := by
  intro α R inst b ht a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.cotrans certificate R l a b h

theorem exact_1950b2ba6c76 : ∀ {α:Type u} (l:List α) {R:α→α→Prop} [DecidableRel R] {a b:α} [IsEquiv α (Peanlib.DestutterExact.NegRel R)], ¬R a b → (l.destutter' R a).length=(l.destutter' R b).length := by
  intro α l R inst a b he hab
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.congrLength certificate R l a b hab

theorem exact_8f32728861e3 : ∀ {α:Type u} {R:α→α→Prop} [DecidableRel R] {a b:α} [IsEquiv α (Peanlib.DestutterExact.NegRel R)] {l:List α}, (l.destutter' R b).length≤((b::l).destutter' R a).length := by
  intro α R inst a b he l
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.consMono certificate R l a b

theorem exact_fd004ec1ecbd : ∀ {α:Type u} {R:α→α→Prop} [DecidableRel R] {a:α} [IsEquiv α (Peanlib.DestutterExact.NegRel R)] {l:List α}, (l.destutter R).length≤((a::l).destutter R).length := by
  intro α R inst a he l
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.mono certificate R l a

theorem exact_8239b1b4abf3 : type_of% @List.length_destutter_ne_le_length_destutter_cons := by
  intro α l a inst
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.monoNe certificate l a

theorem exact_60127bcc6b02 : ∀ {α:Type u} {R:α→α→Prop} [DecidableRel R] [IsEquiv α (Peanlib.DestutterExact.NegRel R)] {l r:List α}, l.Sublist r → l.IsChain R → l.length≤(r.destutter R).length := by
  intro α R inst he l r h chain
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.bound certificate R h chain

theorem exact_62ab11efc858 : type_of% @List.IsChain.length_le_length_destutter_ne := by
  intro α l r inst h chain
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.boundNe certificate h chain

theorem exact_d8ba85d22cf4 : type_of% @List.mem_destutter' := by
  intro α l R inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.memHead certificate R l a

theorem exact_a10f07ef4279 : type_of% @List.isChain_destutter' := by
  intro α R inst l a
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.chainGreedy certificate R l a

theorem exact_366c5f64d989 : type_of% @List.isChain_cons_destutter'_of_rel := by
  intro α R inst l a b hab
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.chainCons certificate R l a b hab

theorem exact_7f8513455a4f : type_of% @List.destutter'_of_isChain_cons := by
  intro α l R inst a h
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.greedyFull certificate R l a h

theorem exact_71fae94692ff : type_of% @List.destutter'_eq_self_iff := by
  intro α l R inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.greedyIff certificate R l a

theorem exact_17664a57acad : type_of% @List.destutter'_ne_nil := by
  intro α l R inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.nonempty certificate R l a

theorem exact_39ce4c29c211 : type_of% @List.isChain_destutter := by
  intro α R inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.chain certificate R l

theorem exact_449d77185371 : type_of% @List.destutter_of_isChain := by
  intro α R inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.full certificate R l h

theorem exact_bf962f4c15c9 : type_of% @List.destutter_eq_self_iff := by
  intro α R inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.selfIff certificate R l

theorem exact_50553b9b8b59 : type_of% @List.destutter_idem := by
  intro α l R inst
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.idem certificate R l

theorem exact_eae003b7ad3a : type_of% @List.destutter_eq_nil := by
  intro α R inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterExact.nilIff certificate R l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_45f8aa4c1582
#print axioms Peanlib.FinFunctionExact.exact_1950b2ba6c76
#print axioms Peanlib.FinFunctionExact.exact_8f32728861e3
#print axioms Peanlib.FinFunctionExact.exact_fd004ec1ecbd
#print axioms Peanlib.FinFunctionExact.exact_8239b1b4abf3
#print axioms Peanlib.FinFunctionExact.exact_60127bcc6b02
#print axioms Peanlib.FinFunctionExact.exact_62ab11efc858
#print axioms Peanlib.FinFunctionExact.exact_d8ba85d22cf4
#print axioms Peanlib.FinFunctionExact.exact_a10f07ef4279
#print axioms Peanlib.FinFunctionExact.exact_366c5f64d989
#print axioms Peanlib.FinFunctionExact.exact_7f8513455a4f
#print axioms Peanlib.FinFunctionExact.exact_71fae94692ff
#print axioms Peanlib.FinFunctionExact.exact_17664a57acad
#print axioms Peanlib.FinFunctionExact.exact_39ce4c29c211
#print axioms Peanlib.FinFunctionExact.exact_449d77185371
#print axioms Peanlib.FinFunctionExact.exact_bf962f4c15c9
#print axioms Peanlib.FinFunctionExact.exact_50553b9b8b59
#print axioms Peanlib.FinFunctionExact.exact_eae003b7ad3a
