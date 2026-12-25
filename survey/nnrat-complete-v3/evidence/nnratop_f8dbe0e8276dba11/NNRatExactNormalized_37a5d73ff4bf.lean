import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
theorem exact_37a5d73ff4bf : ∀ (a b : Peanlib.RatCoreBridge.NNQ), (Peanlib.RatProductBridge.nnmul Replay.arithmetic a b).val = Peanlib.RatProductBridge.rmul Replay.arithmetic a.val b.val := by
  intro a b
  have certificate := Replay.arithmetic 
  exact rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_37a5d73ff4bf
