import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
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
theorem exact_030ca70c3300 : ∀ {a b c d : Int}, Int.lt 0 b → Int.lt 0 d → (Peanlib.RatCoreBridge.rle (Peanlib.RatSignedNormalizeBridge.divSigned a b) (Peanlib.RatSignedNormalizeBridge.divSigned c d) ↔ Int.le (Int.mul a d) (Int.mul c b)) := by
  intro a b c d hb hd
  have certificate := Replay.arithmetic 
  exact by
    cases b with
    | ofNat b =>
      cases d with
      | ofNat d => exact Peanlib.NNRatSignedCrossSupport.normCrossLe certificate a c b d (Peanlib.NNRatSignedCrossSupport.intPosNat b hb) (Peanlib.NNRatSignedCrossSupport.intPosNat d hd)
      | negSucc n => exact False.elim (Peanlib.RatOrderBridge.intNegNotPositive n hd)
    | negSucc n => exact False.elim (Peanlib.RatOrderBridge.intNegNotPositive n hb)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_030ca70c3300
