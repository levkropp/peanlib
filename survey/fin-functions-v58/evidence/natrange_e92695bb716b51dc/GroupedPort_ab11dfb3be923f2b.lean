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
import TakeBoundaryExact
import ListLengthExact
import LastBoundaryExact
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9e3a77939226 : type_of% @List.drop_length_sub_one := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.lastDrop certificate l h

theorem exact_7190e4f4276b : ∀ {α:Type u} (l r:List α) (h:r≠[]),(l++r).getLast (Peanlib.LastBoundaryExact.appendNonempty l r h)=r.getLast h := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.appendLast certificate l r h

theorem exact_d66c9a7070d6 : ∀ {α:Type u} {a:α} (l:List α),(l++[a]).getLast (Peanlib.LastBoundaryExact.appendNonempty l [a] (fun e=>nomatch e))=a := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.appendSingleton certificate l a

theorem exact_ba5af0cfc797 : ∀ {α:Type u} {a:α} (l:List α),(l.concat a).getLast (Peanlib.LastBoundaryExact.concatNonempty l a)=a := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.concatLast certificate l a

theorem exact_4cf9703d9fa0 : type_of% @List.dropLast_append_getLast := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.dropLastAppend certificate l h

theorem exact_485fc3d2c074 : type_of% @List.dropLast_append_getLast? := by
  intro α l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.dropLastAppendQ certificate l a h

theorem exact_221aa6608f1b : type_of% @List.getLast?_append_cons := by
  intro α l a r
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.lastQAppendCons certificate l a r

theorem exact_47ea2c6af7af : type_of% @List.getLast?_append_of_ne_nil := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.lastQAppend certificate l r h

theorem exact_f67dcd20dbe1 : type_of% @List.mem_getLast?_append_of_mem_getLast? := by
  intro α l r a h
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.memLastQAppend certificate l r a h

theorem exact_3bf8a13547a4 : ∀ {α:Type u} {l:List α} {a:α} (h:a∈l),a≠l.getLast (fun e=>by subst l;nomatch h)→a∈l.dropLast := by
  intro α l a h hne
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.memDropLast certificate l a h hne

theorem exact_3d6c3d60af61 : type_of% @List.mem_dropLast_of_mem_of_ne_getLastD := by
  intro α l a d h hne
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.memDropLastD certificate l a d h hne

theorem exact_4422c3d92ba2 : type_of% @List.mem_dropLast_of_mem_of_ne_getLast? := by
  intro α l a h hne
  have certificate := Replay.exportedNegative
  exact Peanlib.LastBoundaryExact.memDropLastQ certificate l a h hne
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9e3a77939226
#print axioms Peanlib.FinFunctionExact.exact_7190e4f4276b
#print axioms Peanlib.FinFunctionExact.exact_d66c9a7070d6
#print axioms Peanlib.FinFunctionExact.exact_ba5af0cfc797
#print axioms Peanlib.FinFunctionExact.exact_4cf9703d9fa0
#print axioms Peanlib.FinFunctionExact.exact_485fc3d2c074
#print axioms Peanlib.FinFunctionExact.exact_221aa6608f1b
#print axioms Peanlib.FinFunctionExact.exact_47ea2c6af7af
#print axioms Peanlib.FinFunctionExact.exact_f67dcd20dbe1
#print axioms Peanlib.FinFunctionExact.exact_3bf8a13547a4
#print axioms Peanlib.FinFunctionExact.exact_3d6c3d60af61
#print axioms Peanlib.FinFunctionExact.exact_4422c3d92ba2
