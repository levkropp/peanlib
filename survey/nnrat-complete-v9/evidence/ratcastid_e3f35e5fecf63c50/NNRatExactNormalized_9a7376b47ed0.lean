import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Init
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_9a7376b47ed0 : ∀ q : Peanlib.RatCoreBridge.NNQ, q=q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)
  exact Peanlib.RatCoreBridge.nnFields certificate.1 certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_9a7376b47ed0
