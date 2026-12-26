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
import SliceSublistExact
import ChainSliceExact
import ChainReverseExact
import FinTupleRepeat
import CycleNextExact
import CycleModExact
import CycleRotateExact
import CycleRotateGeneralExact
import Mathlib.Data.List.Cycle
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c54c1e2ca175 : type_of% @List.pmap_next_eq_rotate_one := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateExact.pmapNext (Peanlib.CycleRotateGeneralExact.cycleCert certificate) l h

theorem exact_ea6c74be2680 : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → l.pmap (Peanlib.CycleModExact.prevCF l) (fun _ h=>h)=l.rotate (l.length-1) := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateExact.pmapPrev (Peanlib.CycleRotateGeneralExact.cycleCert certificate) l h

theorem exact_76e96ae26a85 : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),Peanlib.CycleModExact.prevCF l.reverse a (Peanlib.CycleRotateExact.reverseMemPlain ha)=l.next a ha := by
  intro α inst l h a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateExact.prevReverse (Peanlib.CycleRotateGeneralExact.cycleCert certificate) l h a ha

theorem exact_fae9eeea185b : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),l.reverse.next a (Peanlib.CycleRotateExact.reverseMemPlain ha)=Peanlib.CycleModExact.prevCF l a ha := by
  intro α inst l h a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateExact.nextReverse (Peanlib.CycleRotateGeneralExact.cycleCert certificate) l h a ha

theorem exact_1f142f92feed : ∀ {α:Type u} [DecidableEq α] {l r:List α} (h:l.IsRotated r),l.Nodup → ∀ {a:α} (ha:a∈l),l.next a ha=r.next a (Peanlib.CycleRotateGeneralExact.rotatedMemPlain h ha) := by
  intro α inst l r h hn a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateGeneralExact.rotatedNext certificate l r h hn a ha

theorem exact_a0911937f4fc : ∀ {α:Type u} [DecidableEq α] {l r:List α} (h:l.IsRotated r),l.Nodup → ∀ {a:α} (ha:a∈l),Peanlib.CycleModExact.prevCF l a ha=Peanlib.CycleModExact.prevCF r a (Peanlib.CycleRotateGeneralExact.rotatedMemPlain h ha) := by
  intro α inst l r h hn a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRotateGeneralExact.rotatedPrev certificate l r h hn a ha
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c54c1e2ca175
#print axioms Peanlib.FinFunctionExact.exact_ea6c74be2680
#print axioms Peanlib.FinFunctionExact.exact_76e96ae26a85
#print axioms Peanlib.FinFunctionExact.exact_fae9eeea185b
#print axioms Peanlib.FinFunctionExact.exact_1f142f92feed
#print axioms Peanlib.FinFunctionExact.exact_a0911937f4fc
