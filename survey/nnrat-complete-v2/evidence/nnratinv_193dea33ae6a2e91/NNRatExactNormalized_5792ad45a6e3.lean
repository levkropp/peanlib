import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatInverseSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5792ad45a6e3 : ∀ {q : Peanlib.RatCoreBridge.NNQ}, q ≠ Peanlib.RatCoreBridge.nnzero → Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv q)=Peanlib.RatCoreBridge.nnnum q := by
  intro q h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.NNRatInverseSupport.nnInvGraph q) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) q.val.reduced) (fun e => h (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2))
  exact certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5792ad45a6e3
