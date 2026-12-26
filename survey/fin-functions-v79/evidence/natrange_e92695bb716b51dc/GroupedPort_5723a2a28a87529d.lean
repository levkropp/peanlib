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
import Mathlib.Data.List.MinMax
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a0a0412e4e23 : ∀ {α:Type u} [o:LinearOrder α] (a:α) (l:List α),Peanlib.ListMaxExact.maxDirect (l++[a])=Peanlib.ListMaxOpsExact.botMax (Peanlib.ListMaxExact.maxDirect (l)) (some a) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxConcat certificate l a

theorem exact_103e3c50dcfc : ∀ {α:Type u} [o:LinearOrder α] (a:α) (l:List α),Peanlib.ListMaxExact.maxDirect (a::l)=Peanlib.ListMaxOpsExact.botMax (some a) (Peanlib.ListMaxExact.maxDirect (l)) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxCons certificate l a

theorem exact_72033dc8e908 : ∀ {α:Type u} [o:LinearOrder α] (l r:List α),Peanlib.ListMaxExact.maxDirect (l++r)=Peanlib.ListMaxOpsExact.botMax (Peanlib.ListMaxExact.maxDirect (l)) (Peanlib.ListMaxExact.maxDirect (r)) := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxAppend certificate l r

theorem exact_2823b7f65992 : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {b:WithBot α},(∀ a∈l,Peanlib.ListMaxExact.botLE (some a) (b))→Peanlib.ListMaxExact.botLE (Peanlib.ListMaxExact.maxDirect (l)) (b) := by
  intro α inst l b h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxAll certificate l b h

theorem exact_a20b6697c65e : ∀ {α:Type u} [o:LinearOrder α] {l r:List α},(∀ {a},a∈l→a∈r)→Peanlib.ListMaxExact.botLE (Peanlib.ListMaxExact.maxDirect (l)) (Peanlib.ListMaxExact.maxDirect (r)) := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxMono certificate l r h

theorem exact_20a39b3826dd : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a:α},Peanlib.ListMaxExact.botLE (some a) (Peanlib.ListMaxExact.maxDirect (l))↔∃ b∈l,Peanlib.ListMaxExact.baseLE (a) (b) := by
  intro α inst l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxWitness certificate l a

theorem exact_2a2acf3776be : ∀ {α:Type u} [o:LinearOrder α] {l:List α} {a:α} (h:0<l.length),Peanlib.ListMaxExact.baseLE (a) (Peanlib.ListMaxExact.maxVal Replay.exportedNegative l h)↔Peanlib.ListMaxExact.botLE (some a) (Peanlib.ListMaxExact.maxDirect (l)) := by
  intro α inst l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxValIff certificate l a h

theorem exact_9224dc491a80 : ∀ {α:Type u} [o:LinearOrder α] {l r:List α},l.Perm r→Peanlib.ListMaxExact.maxDirect (l)=Peanlib.ListMaxExact.maxDirect (r) := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.maxPerm certificate l r h

theorem exact_6d465c73347e : ∀ {α:Type u} [o:LinearOrder α] (a:α) (l:List α),Peanlib.ListMaxExact.minDirect (l++[a])=Peanlib.ListMaxOpsExact.topMin (Peanlib.ListMaxExact.minDirect (l)) (some a) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.minConcat certificate l a

theorem exact_cff0c443abd0 : ∀ {α:Type u} [o:LinearOrder α] (a:α) (l:List α),Peanlib.ListMaxExact.minDirect (a::l)=Peanlib.ListMaxOpsExact.topMin (some a) (Peanlib.ListMaxExact.minDirect (l)) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.minCons certificate l a

theorem exact_3caca8e4f9e7 : ∀ {α:Type u} [o:LinearOrder α] (l r:List α),Peanlib.ListMaxExact.minDirect (l++r)=Peanlib.ListMaxOpsExact.topMin (Peanlib.ListMaxExact.minDirect (l)) (Peanlib.ListMaxExact.minDirect (r)) := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.minAppend certificate l r

theorem exact_3bb8169e25e1 : ∀ {α:Type u} [o:LinearOrder α] {l r:List α},l.Perm r→Peanlib.ListMaxExact.minDirect (l)=Peanlib.ListMaxExact.minDirect (r) := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMaxOpsExact.minPerm certificate l r h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a0a0412e4e23
#print axioms Peanlib.FinFunctionExact.exact_103e3c50dcfc
#print axioms Peanlib.FinFunctionExact.exact_72033dc8e908
#print axioms Peanlib.FinFunctionExact.exact_2823b7f65992
#print axioms Peanlib.FinFunctionExact.exact_a20b6697c65e
#print axioms Peanlib.FinFunctionExact.exact_20a39b3826dd
#print axioms Peanlib.FinFunctionExact.exact_2a2acf3776be
#print axioms Peanlib.FinFunctionExact.exact_9224dc491a80
#print axioms Peanlib.FinFunctionExact.exact_6d465c73347e
#print axioms Peanlib.FinFunctionExact.exact_cff0c443abd0
#print axioms Peanlib.FinFunctionExact.exact_3caca8e4f9e7
#print axioms Peanlib.FinFunctionExact.exact_3bb8169e25e1
