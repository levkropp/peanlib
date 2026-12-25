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
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_bfd264cbefcb : ∀ (a b c d : Int), (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatSignedNormalizeBridge.divSigned a b) (Peanlib.RatSignedNormalizeBridge.divSigned c d))=(Peanlib.RatSignedNormalizeBridge.divSigned (Int.mul a d) (Int.mul b c)) := by
  intro a b c d
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSignedFractionSupport.divRaw certificate.1 certificate.2 a b c d
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_bfd264cbefcb
