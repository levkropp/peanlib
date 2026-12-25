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
theorem exact_b48a6fcd291b : ∀ (q : Peanlib.RatCoreBridge.NNQ), (Peanlib.RatProductBridge.nnmul Replay.arithmetic.1 (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnden q)) q)=Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnnum q) := by
  intro q
  have certificate := Replay.arithmetic 
  exact by
    have h := Peanlib.RatProductBridge.nnProductNorm certificate.1 (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnden q)) q
    have s := (Peanlib.RatNormalizeBridge.nnDivScale ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q) q.val.den_nz)
    have z := certificate.2 (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Nat.gcd ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnnum (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q))) (Peanlib.RatCoreBridge.nnden (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q))) (Peanlib.SubgraphSupport.gcdGraph ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.denPos q.val) s.2.1 s.2.2
    exact (h.trans ((congrArg (fun z => Peanlib.RatNormalizeBridge.nnDivNat z (1*(Peanlib.RatCoreBridge.nnden q))) (Nat.mul_comm (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q))).trans (congrArg (Peanlib.RatNormalizeBridge.nnDivNat ((Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q))) (Nat.one_mul (Peanlib.RatCoreBridge.nnden q))))).trans (Peanlib.RatCoreBridge.nnFields z.1 z.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_b48a6fcd291b
