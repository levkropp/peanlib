import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import RatSignedFractionSupport
import RatSignedFractionAddSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_457f7705b504 : ∀ (a b d : Int), (Peanlib.RatSignedNormalizeBridge.divSigned (Int.add a b) d)=(Peanlib.RatAdditionBridge.radd Replay.arithmetic.1 (Peanlib.RatSignedNormalizeBridge.divSigned a d) (Peanlib.RatSignedNormalizeBridge.divSigned b d)) := by
  intro a b d
  have certificate := Replay.arithmetic 
  exact (Peanlib.RatSignedFractionAddSupport.addRawSame certificate.1 certificate.2.1 certificate.2.2 a b d).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_457f7705b504
