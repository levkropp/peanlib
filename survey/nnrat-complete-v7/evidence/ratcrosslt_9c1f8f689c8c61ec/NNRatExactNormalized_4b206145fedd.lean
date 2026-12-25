import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatSignedCrossSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4b206145fedd : ∀ {a b c d : Int}, Int.lt 0 b → Int.lt 0 d → (Peanlib.RatCoreBridge.rlt (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rint a) (Peanlib.RatCoreBridge.rint b)) (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rint c) (Peanlib.RatCoreBridge.rint d)) ↔ Int.lt (Int.mul a d) (Int.mul c b)) := by
  intro a b c d hb hd
  have certificate := Replay.arithmetic 
  exact by
    rw [Peanlib.RatDivisionBridge.rdivInt certificate.1 a b,Peanlib.RatDivisionBridge.rdivInt certificate.1 c d]
    cases b with
    | ofNat b =>
      cases d with
      | ofNat d => exact Peanlib.NNRatSignedCrossSupport.normCrossLt certificate.2 a c b d (Peanlib.NNRatSignedCrossSupport.intPosNat b hb) (Peanlib.NNRatSignedCrossSupport.intPosNat d hd)
      | negSucc n => exact False.elim (Peanlib.RatOrderBridge.intNegNotPositive n hd)
    | negSucc n => exact False.elim (Peanlib.RatOrderBridge.intNegNotPositive n hb)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4b206145fedd
