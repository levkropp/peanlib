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
theorem exact_dc179b4c5233 : ∀ {n : Nat}, (∃ r : Rat, Peanlib.RatCoreBridge.rnat n=Peanlib.RatProductBridge.rmul Replay.arithmetic.1 r r) ↔ (∃ k : Nat, n=k*k) := by
  intro n
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSquareSupport.squareNatCast certificate.1 certificate.2 n
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_dc179b4c5233
