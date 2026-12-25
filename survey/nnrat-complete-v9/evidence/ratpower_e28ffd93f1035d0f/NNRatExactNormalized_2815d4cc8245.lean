import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import RatPowerSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_2815d4cc8245 : ∀ (q : Peanlib.RatCoreBridge.NNQ) (i : Int), (Peanlib.RatPowerSupport.nnzpow Replay.exportedNegative q i).val=Peanlib.RatPowerSupport.rzpow Replay.exportedNegative q.val i := by
  intro q i
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatPowerSupport.coeZPow certificate q i
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2815d4cc8245
