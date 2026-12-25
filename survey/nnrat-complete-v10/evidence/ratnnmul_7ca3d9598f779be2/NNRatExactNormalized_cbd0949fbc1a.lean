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
theorem exact_cbd0949fbc1a : ∀ {p q : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q → Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 p q)=Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic.1 (Peanlib.NNRatLiftSupport.nnTo p) (Peanlib.NNRatLiftSupport.nnTo q) := by
  intro p q h
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNInvSupport.liftDiv' certificate.1 certificate.2.1 certificate.2.2 p q h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_cbd0949fbc1a
