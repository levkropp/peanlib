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
theorem exact_a2c2c960760d : ∀ (q : Rat) (n : Nat), (Peanlib.RatPowerSupport.rpow Replay.exportedNegative q n)=Peanlib.RatSignedNormalizeBridge.divSigned (Int.pow q.num n) (Int.pow (Int.ofNat q.den) n) := by
  intro q n
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatPowerSupport.powNorm certificate q n
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a2c2c960760d
