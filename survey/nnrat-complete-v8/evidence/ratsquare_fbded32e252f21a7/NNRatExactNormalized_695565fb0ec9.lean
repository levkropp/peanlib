import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import RatSquareSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_695565fb0ec9 : ∀ {z : Int}, (∃ r : Rat, Peanlib.RatCoreBridge.rint z=Peanlib.RatProductBridge.rmul Replay.arithmetic.1 r r) ↔ (∃ n : Int, z=Int.mul n n) := by
  intro z
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSquareSupport.squareIntCast certificate.1 certificate.2 z
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_695565fb0ec9
