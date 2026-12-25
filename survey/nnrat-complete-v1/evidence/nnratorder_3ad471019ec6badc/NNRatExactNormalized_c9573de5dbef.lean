import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c9573de5dbef : ∀ {q : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatCoreBridge.rlt Peanlib.RatCoreBridge.rzero q.val ↔ Peanlib.RatOrderBridge.nnlt Peanlib.RatCoreBridge.nnzero q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)
  exact Iff.intro (fun h => (Peanlib.RatOrderBridge.nnPosRaw q).mpr (certificate.mp ((Peanlib.RatOrderBridge.nnPosRaw q).mp h))) (fun h => (Peanlib.RatOrderBridge.nnPosRaw q).mpr (certificate.mpr ((Peanlib.RatOrderBridge.nnPosRaw q).mp h)))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c9573de5dbef
