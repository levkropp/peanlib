import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import NNRatSignedAbsSupport
import RatSquareSupport
import RatSqrtSupport
import Mathlib.Data.Rat.Sqrt
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_384550d24b1d : ∀ q : Rat, (Peanlib.RatSqrtSupport.rsqrt (Peanlib.RatProductBridge.rmul Replay.arithmetic.1 q q))=Peanlib.NNRatSignedAbsSupport.rabs q := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSqrtSupport.sqrtSquare certificate.1 certificate.2.1 certificate.2.2.1 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_384550d24b1d
