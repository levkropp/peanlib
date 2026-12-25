import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatSignedAbsSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_c0af173dfca5 : ∀ q : Rat, Peanlib.NNRatSignedAbsSupport.rabs q=Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat q.num.natAbs) (Int.ofNat q.den) := by
  intro q
  have certificate := Replay.arithmetic 
  exact (show Peanlib.NNRatSignedAbsSupport.rabs q=(⟨Int.ofNat q.num.natAbs,q.den,q.den_nz,q.reduced⟩ : Rat) from Peanlib.RatCoreBridge.ratFields (Peanlib.NNRatSignedAbsSupport.absFields certificate q).1 (Peanlib.NNRatSignedAbsSupport.absFields certificate q).2).trans (Peanlib.RatSignedNormalizeBridge.normSignedCoprime (Int.ofNat q.num.natAbs) q.den q.den_nz q.reduced).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c0af173dfca5
