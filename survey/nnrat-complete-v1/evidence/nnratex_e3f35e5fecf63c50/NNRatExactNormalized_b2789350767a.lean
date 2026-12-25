import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b2789350767a : Peanlib.RatCoreBridge.nnone.val=Peanlib.RatCoreBridge.rnat 1 := by
  have certificate := Replay.arithmetic 1 1
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt Peanlib.RatCoreBridge.nnone).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt Peanlib.RatCoreBridge.nnone))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_b2789350767a
