import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4b42f4a6e610 : ∀ (q : Peanlib.RatCoreBridge.NNQ), (Peanlib.NNRatInverseSupport.nninv q) = Peanlib.RatNormalizeBridge.nnDivNat (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q) := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Nat.gcd (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q)) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv q)) (Peanlib.NNRatInverseSupport.nnInvGraph q) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) q.val.reduced) (Peanlib.SubgraphSupport.gcdGraph (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q))
  exact by
    by_cases h : Peanlib.RatCoreBridge.nnnum q=0
    · have e := certificate.1 h
      exact (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).trans (by rw [h]; exact (Peanlib.RatNormalizeBridge.nnDivZero (Peanlib.RatCoreBridge.nnden q)).symm)
    · have e := certificate.2 h
      have hm : Peanlib.RatCoreBridge.nnnum (Peanlib.RatNormalizeBridge.nnDivNat (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q)) = Peanlib.RatCoreBridge.nnden q := by
        change (Peanlib.RatNormalizeBridge.normNat (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q)).num.natAbs = Peanlib.RatCoreBridge.nnden q; unfold Peanlib.RatNormalizeBridge.normNat; rw [dif_neg h,dif_pos e.1] <;> rfl
      have hd : Peanlib.RatCoreBridge.nnden (Peanlib.RatNormalizeBridge.nnDivNat (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q)) = Peanlib.RatCoreBridge.nnnum q := by
        change (Peanlib.RatNormalizeBridge.normNat (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnnum q)).den = Peanlib.RatCoreBridge.nnnum q; unfold Peanlib.RatNormalizeBridge.normNat; rw [dif_neg h,dif_pos e.1] <;> rfl
      exact Peanlib.RatCoreBridge.nnFields (e.2.1.trans hm.symm) (e.2.2.trans hd.symm)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4b42f4a6e610
