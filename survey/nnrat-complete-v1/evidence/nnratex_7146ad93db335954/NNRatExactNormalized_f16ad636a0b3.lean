import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f16ad636a0b3 : Peanlib.RatCoreBridge.nnden Peanlib.RatCoreBridge.nnzero=1 := by
  have certificate := Replay.arithmetic 
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_f16ad636a0b3
