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
import ArgMaxExact
import ListMaxExact
import ListMaxOpsExact
import ListMaxFoldExact
import Mathlib.Data.List.MinMax
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d9beb7e4ed1d : type_of% @List.argmax_nil := by
  intro α β inst inst2 f
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMaxNil certificate f

theorem exact_bf276a6d7451 : type_of% @List.argmax_singleton := by
  intro α β inst inst2 f a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMaxOne certificate f a

theorem exact_08f0d8b57eb4 : type_of% @List.argmax_concat := by
  intro α β inst inst2 f a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMaxConcat certificate f a l

theorem exact_e5073d8ee1e6 : type_of% @List.maximum_nil := by
  intro α inst inst2
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxNil certificate

theorem exact_2bd45669df71 : type_of% @List.maximum_singleton := by
  intro α inst inst2 a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxOne certificate a

theorem exact_b0c143ea6216 : ∀ {α:Type u} [o:LinearOrder α] [bd:@OrderBot α Peanlib.ArgMaxExact.directPre.toLE] {l:List α},l≠[]→(some (l.foldr Peanlib.ListMaxFoldExact.maxCF ⊥):WithBot α)=Peanlib.ListMaxExact.maxDirect l := by
  intro α inst ord l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.foldMax certificate l h

theorem exact_9875136d2c19 : ∀ {α:Type u} [o:LinearOrder α] [bd:@OrderBot α Peanlib.ArgMaxExact.directPre.toLE] (l:List α) (a:α),(∀ x∈l,Peanlib.ListMaxExact.baseLE (x) (a))→Peanlib.ListMaxExact.baseLE ((l.foldr Peanlib.ListMaxFoldExact.maxCF ⊥)) (a) := by
  intro α inst ord l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxFoldAll certificate l a h

theorem exact_72f0c4cdc8bf : ∀ {α:Type u} [o:LinearOrder α] [bd:@OrderBot α Peanlib.ArgMaxExact.directPre.toLE] {l:List α} {a x:α},x∈l→Peanlib.ListMaxExact.baseLE (a) (x)→Peanlib.ListMaxExact.baseLE (a) ((l.foldr Peanlib.ListMaxFoldExact.maxCF ⊥)) := by
  intro α inst ord l a x hx h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxFoldBound certificate l a x ⊥ hx h

theorem exact_79e946fd43c9 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a x:α} (d:α),x∈l→Peanlib.ListMaxExact.baseLE (a) (x)→Peanlib.ListMaxExact.baseLE (a) ((l.foldr Peanlib.ListMaxFoldExact.maxCF d)) := by
  intro α inst l a x d hx h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxFoldBound certificate l a x d hx h

theorem exact_ecc98118aa30 : ∀ {α:Type u} [o:LinearOrder α] (l:List α) (d:α),(@List.max? α o.toMax l).getD d=WithBot.unbotD d (Peanlib.ListMaxExact.maxDirect l) := by
  intro α inst l d
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.maxDefault certificate l d

theorem exact_70271604d2bd : type_of% @List.argmin_nil := by
  intro α β inst inst2 f
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMinNil certificate f

theorem exact_2b1cb5dc37f7 : type_of% @List.argmin_singleton := by
  intro α β inst inst2 f a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMinOne certificate f a

theorem exact_1f26ff606c86 : type_of% @List.argmin_concat := by
  intro α β inst inst2 f a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.argMinConcat certificate f a l

theorem exact_23c0a21a90af : type_of% @List.minimum_nil := by
  intro α inst inst2
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.minNil certificate

theorem exact_3cee62a9ad01 : type_of% @List.minimum_singleton := by
  intro α inst inst2 a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.minOne certificate a

theorem exact_324eb6f4d986 : ∀ {α:Type u} [o:LinearOrder α] [bd:@OrderTop α Peanlib.ArgMaxExact.directPre.toLE] {l:List α},l≠[]→(some (l.foldr Peanlib.ListMaxFoldExact.minCF ⊤):WithTop α)=Peanlib.ListMaxExact.minDirect l := by
  intro α inst ord l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.foldMin certificate l h

theorem exact_e188242cc5df : ∀ {α:Type u} [o:LinearOrder α] (l:List α) (d:α),(@List.min? α o.toMin l).getD d=WithTop.untopD d (Peanlib.ListMaxExact.minDirect l) := by
  intro α inst l d
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxFoldExact.minDefault certificate l d
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d9beb7e4ed1d
#print axioms Peanlib.FinFunctionExact.exact_bf276a6d7451
#print axioms Peanlib.FinFunctionExact.exact_08f0d8b57eb4
#print axioms Peanlib.FinFunctionExact.exact_e5073d8ee1e6
#print axioms Peanlib.FinFunctionExact.exact_2bd45669df71
#print axioms Peanlib.FinFunctionExact.exact_b0c143ea6216
#print axioms Peanlib.FinFunctionExact.exact_9875136d2c19
#print axioms Peanlib.FinFunctionExact.exact_72f0c4cdc8bf
#print axioms Peanlib.FinFunctionExact.exact_79e946fd43c9
#print axioms Peanlib.FinFunctionExact.exact_ecc98118aa30
#print axioms Peanlib.FinFunctionExact.exact_70271604d2bd
#print axioms Peanlib.FinFunctionExact.exact_2b1cb5dc37f7
#print axioms Peanlib.FinFunctionExact.exact_1f26ff606c86
#print axioms Peanlib.FinFunctionExact.exact_23c0a21a90af
#print axioms Peanlib.FinFunctionExact.exact_3cee62a9ad01
#print axioms Peanlib.FinFunctionExact.exact_324eb6f4d986
#print axioms Peanlib.FinFunctionExact.exact_e188242cc5df
