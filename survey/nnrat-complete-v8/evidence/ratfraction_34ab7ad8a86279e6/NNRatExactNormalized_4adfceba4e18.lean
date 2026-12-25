import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import RatSignedFractionSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4adfceba4e18 : ∀ {x : Int}, x≠0 → ∀ (n d : Int), (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatSignedNormalizeBridge.divSigned x n) (Peanlib.RatSignedNormalizeBridge.divSigned x d))=(Peanlib.RatSignedNormalizeBridge.divSigned d n) := by
  intro x hx n d
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSignedFractionSupport.cancelDivRight certificate.1 certificate.2 hx n d
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4adfceba4e18
