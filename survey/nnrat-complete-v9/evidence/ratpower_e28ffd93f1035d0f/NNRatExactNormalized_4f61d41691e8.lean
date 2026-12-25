import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import RatPowerSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4f61d41691e8 : ∀ (q : Rat) (n : Nat), (Peanlib.RatPowerSupport.rpow Replay.exportedNegative q n)=Peanlib.RatSignedNormalizeBridge.normSigned (Int.pow q.num n) (Nat.pow q.den n) := by
  intro q n
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatPowerSupport.powNorm certificate q n
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4f61d41691e8
