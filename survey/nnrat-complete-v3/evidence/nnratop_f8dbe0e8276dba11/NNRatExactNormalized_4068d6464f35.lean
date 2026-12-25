import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4068d6464f35 : ∀ (q : Peanlib.RatCoreBridge.NNQ), Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnnum q)) (Peanlib.RatCoreBridge.nnNat (Peanlib.RatCoreBridge.nnden q)) = q := by
  intro q
  have certificate := Replay.arithmetic 
  exact Subtype.ext (((Peanlib.RatDivisionBridge.rdivInt certificate (Int.ofNat (Peanlib.RatCoreBridge.nnnum q)) (Int.ofNat (Peanlib.RatCoreBridge.nnden q))).trans (Peanlib.NNRatDivisionExtras.normSignedNat (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q))).trans (Peanlib.NNRatDivisionExtras.normNatReduced q))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4068d6464f35
