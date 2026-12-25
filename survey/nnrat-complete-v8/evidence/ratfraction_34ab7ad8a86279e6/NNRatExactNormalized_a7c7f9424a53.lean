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
theorem exact_a7c7f9424a53 : ∀ {x : Int}, x≠0 → ∀ (n d : Int), (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatSignedNormalizeBridge.divSigned n x) (Peanlib.RatSignedNormalizeBridge.divSigned d x))=(Peanlib.RatSignedNormalizeBridge.divSigned n d) := by
  intro x hx n d
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSignedFractionSupport.cancelDivLeft certificate.1 certificate.2 hx n d
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a7c7f9424a53
