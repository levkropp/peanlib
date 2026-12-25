import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5256358d70f9 : ∀ {q : Peanlib.RatCoreBridge.NNQ}, q.val.num.natAbs = Peanlib.RatCoreBridge.nnnum q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q)
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5256358d70f9
