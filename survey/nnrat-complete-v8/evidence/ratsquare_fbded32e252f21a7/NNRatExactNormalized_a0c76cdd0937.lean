import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import RatSquareSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_a0c76cdd0937 : ∀ {q : Rat}, (∃ r : Rat, q=Peanlib.RatProductBridge.rmul Replay.arithmetic.1 r r) ↔ (∃ n : Int, q.num=Int.mul n n) ∧ (∃ n : Nat, q.den=n*n) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSquareSupport.squareIff certificate.1 certificate.2 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a0c76cdd0937
