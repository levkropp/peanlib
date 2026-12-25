import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c7272b1080a3 : ∀ {q : Peanlib.RatCoreBridge.NNQ}, q.val.den = Peanlib.RatCoreBridge.nnden q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnden q)
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c7272b1080a3
