import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatInverseSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bdee55bf9182 : ∀ (q : Peanlib.RatCoreBridge.NNQ), (Peanlib.NNRatInverseSupport.nninv q).val = Peanlib.RatCoreBridge.rinv q.val := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.NNRatInverseSupport.nnInvGraph q)
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt (Peanlib.NNRatInverseSupport.nninv q)).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt (Peanlib.NNRatInverseSupport.nninv q)))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_bdee55bf9182
