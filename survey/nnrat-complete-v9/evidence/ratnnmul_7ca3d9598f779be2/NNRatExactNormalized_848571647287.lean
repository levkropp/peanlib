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
import NNRatSubSupport
import RatToNNMulSupport
import RatToNNInvSupport
import Mathlib.Data.NNRat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_848571647287 : ∀ q : Rat, Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatCoreBridge.rinv q)=Peanlib.NNRatInverseSupport.nninv (Peanlib.NNRatLiftSupport.nnTo q) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNInvSupport.liftInv certificate.2.1 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_848571647287
