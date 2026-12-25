import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c0410cbc8b72 : Peanlib.RatCoreBridge.nnzero=Peanlib.RatCoreBridge.nnzero := by
  have certificate := Replay.arithmetic 0 1
  exact Peanlib.RatCoreBridge.nnFields certificate.1 certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c0410cbc8b72
