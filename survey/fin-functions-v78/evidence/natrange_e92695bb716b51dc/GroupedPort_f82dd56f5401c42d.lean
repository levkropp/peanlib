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
import InitsTailsExact
import ArgMaxExact
import ListMaxExact
import Mathlib.Data.List.MinMax
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6a4b1905dadd : type_of% @List.maximum_mem := by
  intro α inst inst2 l m h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxRawMem certificate l m h

theorem exact_b5b03648f78f : type_of% @List.maximum_eq_bot := by
  intro α inst inst2 l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxRawNone certificate l

theorem exact_31f1ad6c3ff2 : type_of% @List.not_maximum_lt_of_mem := by
  intro α inst inst2 l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxRawNotLt certificate l a m ha hm

theorem exact_15cfbd51969a : ∀ {α:Type u} [p:Preorder α] [DecidableLT α] {l:List α} {a:α},a∈l→¬@LT.lt (WithBot α) (@WithBot.instLT α p.toLT) l.maximum (some a) := by
  intro α inst inst2 l a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxRawNotLtQ certificate l a ha

theorem exact_f6b4b49263e1 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a m:α},a∈l→Peanlib.ListMaxExact.maxDirect l=some m→Peanlib.ListMaxExact.baseLE (a) (m) := by
  intro α inst l a m ha hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxLeOfMem certificate l a m ha hm

theorem exact_d40b21dbaabc : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a:α},a∈l→Peanlib.ListMaxExact.botLE (some a) (Peanlib.ListMaxExact.maxDirect l) := by
  intro α inst l a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxMemQ certificate l a ha

theorem exact_052c384157e2 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {m:α},Peanlib.ListMaxExact.maxDirect l=some m↔m∈l∧∀ a∈l,Peanlib.ListMaxExact.baseLE (a) (m) := by
  intro α inst l m
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxEq certificate l m

theorem exact_20b090d8b389 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} ,l≠[]→Peanlib.ListMaxExact.maxDirect l≠none := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxNonempty certificate l h

theorem exact_da0d39d5d84c : ∀ {α:Type u} [o:LinearOrder α] {l:List α} ,0<l.length→Peanlib.ListMaxExact.maxDirect l≠none := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxPositive certificate l h

theorem exact_f515f54e565f : ∀ {α:Type u} [o:LinearOrder α] {l:List α} (h:0<l.length),(some (Peanlib.ListMaxExact.maxVal Replay.exportedNegative l h):WithBot α)=Peanlib.ListMaxExact.maxDirect l := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxValCoe certificate l h

theorem exact_2af709fea284 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} (h:0<l.length),Peanlib.ListMaxExact.maxVal Replay.exportedNegative l h∈l := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxValMem certificate l h

theorem exact_417043a87086 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a:α},a∈l→∀ (h:0<l.length),Peanlib.ListMaxExact.baseLE (a) (Peanlib.ListMaxExact.maxVal Replay.exportedNegative l h) := by
  intro α inst l a ha h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.maxValBound certificate l a ha h

theorem exact_a4d14e2846ba : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {i:Nat} (hi:i<l.length) (h:0<l.length),Peanlib.ListMaxExact.baseLE (l.get ⟨i,hi⟩) (Peanlib.ListMaxExact.maxVal Replay.exportedNegative l h) := by
  intro α inst l i hi h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.getMax certificate l i hi h

theorem exact_987531dfaf0a : type_of% @List.minimum_mem := by
  intro α inst inst2 l m h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minRawMem certificate l m h

theorem exact_5ed2f9cbe8fa : type_of% @List.minimum_eq_top := by
  intro α inst inst2 l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minRawNone certificate l

theorem exact_e5b1c989b1a2 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {m:α},Peanlib.ListMaxExact.minDirect l=some m↔m∈l∧∀ a∈l,Peanlib.ListMaxExact.baseLE (m) (a) := by
  intro α inst l m
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minEq certificate l m

theorem exact_42af4596c00a : ∀ {α:Type u} [o:LinearOrder α] {l:List α} ,l≠[]→Peanlib.ListMaxExact.minDirect l≠none := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minNonempty certificate l h

theorem exact_d9ddfba0d382 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} ,0<l.length→Peanlib.ListMaxExact.minDirect l≠none := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minPositive certificate l h

theorem exact_0d068688bffd : ∀ {α:Type u} [o:LinearOrder α] {l:List α} (h:0<l.length),(some (Peanlib.ListMaxExact.minVal Replay.exportedNegative l h):WithTop α)=Peanlib.ListMaxExact.minDirect l := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minValCoe certificate l h

theorem exact_e7fb735f37c3 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} (h:0<l.length),Peanlib.ListMaxExact.minVal Replay.exportedNegative l h∈l := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxExact.minValMem certificate l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6a4b1905dadd
#print axioms Peanlib.FinFunctionExact.exact_b5b03648f78f
#print axioms Peanlib.FinFunctionExact.exact_31f1ad6c3ff2
#print axioms Peanlib.FinFunctionExact.exact_15cfbd51969a
#print axioms Peanlib.FinFunctionExact.exact_f6b4b49263e1
#print axioms Peanlib.FinFunctionExact.exact_d40b21dbaabc
#print axioms Peanlib.FinFunctionExact.exact_052c384157e2
#print axioms Peanlib.FinFunctionExact.exact_20b090d8b389
#print axioms Peanlib.FinFunctionExact.exact_da0d39d5d84c
#print axioms Peanlib.FinFunctionExact.exact_f515f54e565f
#print axioms Peanlib.FinFunctionExact.exact_2af709fea284
#print axioms Peanlib.FinFunctionExact.exact_417043a87086
#print axioms Peanlib.FinFunctionExact.exact_a4d14e2846ba
#print axioms Peanlib.FinFunctionExact.exact_987531dfaf0a
#print axioms Peanlib.FinFunctionExact.exact_5ed2f9cbe8fa
#print axioms Peanlib.FinFunctionExact.exact_e5b1c989b1a2
#print axioms Peanlib.FinFunctionExact.exact_42af4596c00a
#print axioms Peanlib.FinFunctionExact.exact_d9ddfba0d382
#print axioms Peanlib.FinFunctionExact.exact_0d068688bffd
#print axioms Peanlib.FinFunctionExact.exact_e7fb735f37c3
