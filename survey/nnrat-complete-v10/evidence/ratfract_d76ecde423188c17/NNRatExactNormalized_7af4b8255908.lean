import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import NNRatCeilSupport
import NNRatSignedAbsSupport
import RatIntQuotSupport
import RatFloorSupport
import RatFractSupport
import Mathlib.Data.Rat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_7af4b8255908 : ∀ q : Rat, (Peanlib.RatFractSupport.rfract Replay.arithmetic.1 q).den=q.den := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatFractSupport.fractDen certificate.1 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_7af4b8255908
