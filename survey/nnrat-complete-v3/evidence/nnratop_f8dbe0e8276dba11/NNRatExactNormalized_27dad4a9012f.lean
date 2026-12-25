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
theorem exact_27dad4a9012f : ∀ (a b : Nat), Peanlib.RatNormalizeBridge.nnDivNat a b = Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic (Peanlib.RatCoreBridge.nnNat a) (Peanlib.RatCoreBridge.nnNat b) := by
  intro a b
  have certificate := Replay.arithmetic 
  exact Subtype.ext ((Peanlib.RatDivisionBridge.rdivInt certificate (Int.ofNat a) (Int.ofNat b)).trans (Peanlib.NNRatDivisionExtras.normSignedNat a b)).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_27dad4a9012f
