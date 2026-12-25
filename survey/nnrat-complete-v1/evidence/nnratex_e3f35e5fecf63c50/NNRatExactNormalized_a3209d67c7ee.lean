import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a3209d67c7ee : Peanlib.RatCoreBridge.nnzero.val=Peanlib.RatCoreBridge.rnat 0 := by
  have certificate := Replay.arithmetic 0 1
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt Peanlib.RatCoreBridge.nnzero).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt Peanlib.RatCoreBridge.nnzero))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a3209d67c7ee
