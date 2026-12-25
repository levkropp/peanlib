import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_8f5ba5ffdb1f : ∀ n : Nat, Peanlib.RatCoreBridge.rnat n=Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat n) 1 := by
  intro n
  have certificate := Replay.arithmetic n 1 (Nat.gcd n 1) (Peanlib.SubgraphSupport.gcdGraph n 1)
  exact (Peanlib.RatSignedNormalizeBridge.normSignedCoprime (Int.ofNat n) 1 (fun e => Nat.noConfusion e) (certificate.mp (Peanlib.RatCoreBridge.reducedRealize _ _ (Peanlib.RatCoreBridge.gcdOne n)))).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_8f5ba5ffdb1f
