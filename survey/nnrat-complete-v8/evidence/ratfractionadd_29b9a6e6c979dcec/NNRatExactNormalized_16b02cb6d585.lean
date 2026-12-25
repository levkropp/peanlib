import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import RatSignedFractionSupport
import RatSignedFractionAddSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_16b02cb6d585 : ∀ (a b : Int) {d : Nat}, d≠0 → (Peanlib.RatAdditionBridge.radd Replay.arithmetic.1 (Peanlib.RatSignedNormalizeBridge.normSigned a d) (Peanlib.RatSignedNormalizeBridge.normSigned b d))=Peanlib.RatSignedNormalizeBridge.normSigned (Int.add a b) d := by
  intro a b d h
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSignedFractionAddSupport.addRawSame certificate.1 certificate.2.1 certificate.2.2 a b (Int.ofNat d)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_16b02cb6d585
