import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatSignedCrossSupport
import RatToNNCutSupport
import RatToNNAddLeSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_5e06a2ee3a44 : ∀ {p q : Rat}, Peanlib.RatOrderBridge.nnle (Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.radd Replay.arithmetic.1 q p)) (Peanlib.RatAdditionBridge.nnadd Replay.arithmetic.1 (Peanlib.NNRatLiftSupport.nnTo q) (Peanlib.NNRatLiftSupport.nnTo p)) := by
  intro p q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNAddLeSupport.addToLe certificate.1 certificate.2.1 certificate.2.2.1 certificate.2.2.2 p q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5e06a2ee3a44
