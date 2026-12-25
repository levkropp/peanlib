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
theorem exact_7f932d338b5f : ∀ (a : Nat) (b : Int) (n : Nat), Peanlib.RatPowerSupport.rpow (Peanlib.RatPowerCrossSupport.powSide Replay.exportedNegative) (Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat a) b) n=Peanlib.RatSignedNormalizeBridge.divSigned (Int.pow (Int.ofNat a) n) (Int.pow b n) := by
  intro a b n
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatPowerCrossSupport.fractionPow certificate (Int.ofNat a) b n
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_7f932d338b5f
