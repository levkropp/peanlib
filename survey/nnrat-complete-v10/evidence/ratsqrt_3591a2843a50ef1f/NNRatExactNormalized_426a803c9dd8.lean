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
theorem exact_426a803c9dd8 : ∀ q : Rat, (∃ r : Rat, (Peanlib.RatProductBridge.rmul Replay.arithmetic.1 r r)=q) ↔ (Peanlib.RatProductBridge.rmul Replay.arithmetic.1 (Peanlib.RatSqrtSupport.rsqrt q) (Peanlib.RatSqrtSupport.rsqrt q))=q := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSqrtSupport.existsSquare certificate.1 certificate.2.1 certificate.2.2.1 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_426a803c9dd8
