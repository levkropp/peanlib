import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import RatSignedFractionSupport
import RatPowerSupport
import RatPowerCrossSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_a52e604d0c54 : ∀ (a b n : Nat), Peanlib.RatPowerSupport.rpow (Peanlib.RatPowerCrossSupport.powSide Replay.exportedNegative) (Peanlib.RatSignedNormalizeBridge.normSigned (Int.ofNat a) b) n=Peanlib.RatSignedNormalizeBridge.normSigned (Int.pow (Int.ofNat a) n) (Nat.pow b n) := by
  intro a b n
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatPowerCrossSupport.fractionPow certificate (Int.ofNat a) (Int.ofNat b) n
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a52e604d0c54
