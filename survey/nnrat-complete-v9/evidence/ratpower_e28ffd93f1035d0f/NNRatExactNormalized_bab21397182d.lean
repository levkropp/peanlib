import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import RatPowerSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_bab21397182d : ∀ (q : Peanlib.RatCoreBridge.NNQ) (n : Nat), (Peanlib.RatPowerSupport.nnPow Replay.exportedNegative q n).val=(Peanlib.RatPowerSupport.rpow Replay.exportedNegative q.val n) := by
  intro q n
  have certificate := Replay.exportedNegative 
  exact (Peanlib.RatPowerSupport.powNorm certificate q.val n).trans (Peanlib.RatSignedNormalizeBridge.normSignedCoprime _ _ (Peanlib.RatPowerSupport.rpow certificate q.val n).den_nz (Peanlib.RatPowerSupport.rpow certificate q.val n).reduced)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_bab21397182d
