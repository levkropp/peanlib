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
theorem exact_c9924e6ce940 : ∀ {q : Rat}, Peanlib.NNRatLiftSupport.nnTo q=Peanlib.RatCoreBridge.nnzero ↔ Peanlib.RatCoreBridge.rle q Peanlib.RatCoreBridge.rzero := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos q.num) (Peanlib.RatOrderBridge.ineg q.num) q.den
  exact by
    constructor
    · intro e
      have h := congrArg Subtype.val e
      change Peanlib.NNRatLiftSupport.rmax q Peanlib.RatCoreBridge.rzero=Peanlib.RatCoreBridge.rzero at h
      unfold Peanlib.NNRatLiftSupport.rmax at h
      split at h
      · rename_i h0; exact h0
      · exact (Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mpr (certificate.2.1 ⟨congrArg (fun a : Rat => Peanlib.RatOrderBridge.ipos a.num) h,congrArg (fun a : Rat => Peanlib.RatOrderBridge.ineg a.num) h⟩)
    · intro h; apply Subtype.ext
      change Peanlib.NNRatLiftSupport.rmax q Peanlib.RatCoreBridge.rzero=Peanlib.RatCoreBridge.rzero
      unfold Peanlib.NNRatLiftSupport.rmax
      rw [if_pos ((Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mpr (certificate.1 ((Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mp h)).1)]
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c9924e6ce940
