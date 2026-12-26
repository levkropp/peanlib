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
import InitsTailsRelations
import PrefixExact
import PairwiseIndexExact
import Mathlib.Data.List.Pairwise
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e5e57d0ec086 : type_of% @List.Pairwise.forall_of_forall := by
  intro α R l inst d h a ha b hb
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.forallSymm certificate R l d h ha hb

theorem exact_c7e78de5dd57 : type_of% @List.Pairwise.forall := by
  intro α R l inst h a ha b hb hne
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.forallDistinct certificate R l h ha hb hne

theorem exact_1017e63a0e22 : type_of% @List.Pairwise.set_pairwise := by
  intro α R l h inst
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.setPairwise certificate R l h

theorem exact_e1258ce91bfc : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} (h:l.Pairwise R) (ha:a∈l.tail),R (l.head (fun e=>by subst l;nomatch ha)) a := by
  intro α R l a h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.headTail certificate R l a h ha

theorem exact_77bd845a285c : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} (h:l.Pairwise R) (ha:a∈l),R (l.head (Peanlib.PairwiseIndexExact.neMem ha)) (l.head (Peanlib.PairwiseIndexExact.neMem ha))→R (l.head (Peanlib.PairwiseIndexExact.neMem ha)) a := by
  intro α R l a h ha hh
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.headHead certificate R l a h ha hh

theorem exact_680fda127033 : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} [Std.Refl R] (h:l.Pairwise R) (ha:a∈l),R (l.head (Peanlib.PairwiseIndexExact.neMem ha)) a := by
  intro α R l a inst h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.headRefl certificate R l a h ha

theorem exact_c9b806393a5e : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} (h:l.Pairwise R) (ha:a∈l.dropLast),R a (l.getLast (fun e=>by subst l;nomatch ha)) := by
  intro α R l a h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.lastDrop certificate R l a h ha

theorem exact_5bc9414092aa : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} (h:l.Pairwise R) (ha:a∈l),R (l.getLast (Peanlib.PairwiseIndexExact.neMem ha)) (l.getLast (Peanlib.PairwiseIndexExact.neMem ha))→R a (l.getLast (Peanlib.PairwiseIndexExact.neMem ha)) := by
  intro α R l a h ha hl
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.lastLast certificate R l a h ha hl

theorem exact_e91124f9c7ff : ∀ {α:Type u} {R:α→α→Prop} {l:List α} {a:α} [Std.Refl R] (h:l.Pairwise R) (ha:a∈l),R a (l.getLast (Peanlib.PairwiseIndexExact.neMem ha)) := by
  intro α R l a inst h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.lastRefl certificate R l a h ha

theorem exact_3b226f28f2a4 : type_of% @List.Pairwise.head!_le := by
  intro α R l a inst inst2 h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.headBang certificate R l a h ha

theorem exact_df9e0ab80ad3 : type_of% @List.Pairwise.rel_get_of_lt := by
  intro α R l h a b hab
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.orderedFin certificate R l h a b hab

theorem exact_bcf59664c098 : type_of% @List.Pairwise.rel_get_of_le := by
  intro α R inst l h a b hab
  have certificate := Replay.exportedNegative
  exact Peanlib.PairwiseIndexExact.orderedLe certificate R l h a b hab
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e5e57d0ec086
#print axioms Peanlib.FinFunctionExact.exact_c7e78de5dd57
#print axioms Peanlib.FinFunctionExact.exact_1017e63a0e22
#print axioms Peanlib.FinFunctionExact.exact_e1258ce91bfc
#print axioms Peanlib.FinFunctionExact.exact_77bd845a285c
#print axioms Peanlib.FinFunctionExact.exact_680fda127033
#print axioms Peanlib.FinFunctionExact.exact_c9b806393a5e
#print axioms Peanlib.FinFunctionExact.exact_5bc9414092aa
#print axioms Peanlib.FinFunctionExact.exact_e91124f9c7ff
#print axioms Peanlib.FinFunctionExact.exact_3b226f28f2a4
#print axioms Peanlib.FinFunctionExact.exact_df9e0ab80ad3
#print axioms Peanlib.FinFunctionExact.exact_bcf59664c098
