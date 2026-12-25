import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_de358e8dd9df : ∀ {q : Rat}, Peanlib.RatOrderBridge.nnlt Peanlib.RatCoreBridge.nnzero (Peanlib.NNRatLiftSupport.nnTo q) ↔ Peanlib.RatCoreBridge.rlt Peanlib.RatCoreBridge.rzero q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos q.num) (Peanlib.RatOrderBridge.ineg q.num) q.den
  exact by
    change Peanlib.RatCoreBridge.rlt Peanlib.RatCoreBridge.rzero (Peanlib.NNRatLiftSupport.rmax q Peanlib.RatCoreBridge.rzero) ↔ Peanlib.RatCoreBridge.rlt Peanlib.RatCoreBridge.rzero q
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h
      exact ⟨fun h0 => False.elim (Nat.not_lt_zero 0 ((Peanlib.RatSignedNormalizeBridge.ratPosSign Peanlib.RatCoreBridge.rzero).mp h0)),fun hp => False.elim ((certificate.1 ((Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mp h)).2 ((Peanlib.RatSignedNormalizeBridge.ratPosSign q).mp hp))⟩
    · exact Iff.rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_de358e8dd9df
