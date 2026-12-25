import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_06deae57ddec : ∀ (n d : Nat), (⟨Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat n) (Int.ofNat d), (Eq.mp (congrArg (Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero) (Peanlib.NNRatDivisionExtras.normSignedNat n d).symm) (Peanlib.RatNormalizeBridge.normNonneg n d))⟩ : Peanlib.RatCoreBridge.NNQ) = Peanlib.RatNormalizeBridge.nnDivNat n d := by
  intro n d
  have certificate := Replay.arithmetic 
  exact Subtype.ext (let e := Peanlib.RatDivisionBridge.rdivInt certificate (Int.ofNat n) (Int.ofNat d); ((e.trans (Peanlib.NNRatDivisionExtras.normSignedNat n d)).symm).trans e).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_06deae57ddec
