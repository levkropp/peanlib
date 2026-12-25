import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8915f56fc36c : ∀ (a b : Peanlib.RatCoreBridge.NNQ), (Peanlib.RatAdditionBridge.nnadd Replay.arithmetic a b).val = Peanlib.RatAdditionBridge.radd Replay.arithmetic a.val b.val := by
  intro a b
  have certificate := Replay.arithmetic 
  exact rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_8915f56fc36c
