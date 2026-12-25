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
theorem exact_fb9965758e87 : ∀ q : Rat, Peanlib.RatCoreBridge.rle q (Peanlib.NNRatLiftSupport.nnTo q).val := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos q.num) (Peanlib.RatOrderBridge.ineg q.num) q.den
  exact by
    change Peanlib.RatCoreBridge.rle q (Peanlib.NNRatLiftSupport.rmax q Peanlib.RatCoreBridge.rzero)
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h; exact (Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mpr (certificate.1 ((Peanlib.RatSignedNormalizeBridge.ratNonposSign q).mp h)).1
    · exact (Peanlib.RatOrderBridge.ratLeCross q q).mpr certificate.2.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_fb9965758e87
