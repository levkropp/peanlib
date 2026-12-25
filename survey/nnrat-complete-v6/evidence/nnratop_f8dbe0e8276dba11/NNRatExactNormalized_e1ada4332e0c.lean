import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_e1ada4332e0c : ∀ q : Rat, Peanlib.RatDivisionBridge.rdiv Replay.arithmetic (Peanlib.RatCoreBridge.rint q.num) (Peanlib.RatCoreBridge.rnat q.den)=q := by
  intro q
  have certificate := Replay.arithmetic 
  exact (Peanlib.RatDivisionBridge.rdivInt certificate q.num (Int.ofNat q.den)).trans (Peanlib.RatSignedNormalizeBridge.normSignedCoprime q.num q.den q.den_nz q.reduced)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_e1ada4332e0c
