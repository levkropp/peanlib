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
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_b86d26204122 : ∀ {p q : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero p → Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatProductBridge.rmul Replay.arithmetic.1 p q)=Peanlib.RatProductBridge.nnmul Replay.arithmetic.1 (Peanlib.NNRatLiftSupport.nnTo p) (Peanlib.NNRatLiftSupport.nnTo q) := by
  intro p q hp
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNMulSupport.liftMul certificate.1 certificate.2.1 certificate.2.2 p q hp
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_b86d26204122
