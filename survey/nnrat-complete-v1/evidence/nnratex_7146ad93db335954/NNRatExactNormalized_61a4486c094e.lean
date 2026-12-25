import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_61a4486c094e : Peanlib.RatCoreBridge.nnnum Peanlib.RatCoreBridge.nnone=1 := by
  have certificate := Replay.arithmetic 
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_61a4486c094e
