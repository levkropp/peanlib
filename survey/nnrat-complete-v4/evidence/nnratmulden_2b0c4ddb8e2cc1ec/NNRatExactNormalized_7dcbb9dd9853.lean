import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_7dcbb9dd9853 : ∀ (q : Peanlib.RatCoreBridge.NNQ), (Peanlib.RatProductBridge.nnmul Replay.arithmetic.1 q (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnden q)))=Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnnum q) := by
  intro q
  have certificate := Replay.arithmetic 
  exact by
    have h := Peanlib.RatProductBridge.nnProductNorm certificate.1 q (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnden q))
    have s := (Peanlib.RatNormalizeBridge.nnDivScale ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q) q.val.den_nz)
    have z := certificate.2 (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Nat.gcd ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnnum (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q))) (Peanlib.RatCoreBridge.nnden (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q))) (Peanlib.SubgraphSupport.gcdGraph ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.denPos q.val) s.2.1 s.2.2
    exact (h.trans (congrArg (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q))) (Nat.mul_one (Peanlib.RatCoreBridge.nnden q)))).trans (Peanlib.RatCoreBridge.nnFields z.1 z.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_7dcbb9dd9853
