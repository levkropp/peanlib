import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import FinTupleIndex
import ListNodupCount
import ListOffDiagIndex
import Mathlib.Data.List.OffDiag
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_88f32c7c16f8 : ∀ {α:Type u} {l:List α} {x:α×α}, x∈l.offDiag↔∃ (i:Nat) (hi:i<l.length) (j:Nat) (hj:j<l.length), i≠j ∧ l.get ⟨i,hi⟩=x.fst ∧ l.get ⟨j,hj⟩=x.snd := by
  intro α l x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagIndex.offDiagNat certificate l x

theorem exact_b9e3cb2568b8 : type_of% @List.Nodup.mem_offDiag := by
  intro α l h x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagIndex.nodupOffDiagMem certificate l h x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_88f32c7c16f8
#print axioms Peanlib.FinFunctionExact.exact_b9e3cb2568b8
