import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatSignedAbsSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_5b1372d98cb6 : ∀ (n d : Int), Peanlib.RatSignedNormalizeBridge.divSigned n (Int.neg d)=Peanlib.RatSignedNormalizeBridge.divSigned (Int.neg n) d := by
  intro n d
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos n) (Peanlib.RatOrderBridge.ineg n) (Peanlib.RatOrderBridge.ipos (Int.neg n)) (Peanlib.RatOrderBridge.ineg (Int.neg n)) (Peanlib.RatOrderBridge.ipos (Int.neg (Int.neg n))) (Peanlib.RatOrderBridge.ineg (Int.neg (Int.neg n))) (Peanlib.NNRatSignedAbsSupport.negCoords n).1 (Peanlib.NNRatSignedAbsSupport.negCoords n).2 (Peanlib.NNRatSignedAbsSupport.negCoords (Int.neg n)).1 (Peanlib.NNRatSignedAbsSupport.negCoords (Int.neg n)).2
  exact by
    have nn : (Int.neg (Int.neg n))=n := (Peanlib.RatOrderBridge.decode (Int.neg (Int.neg n))).symm.trans ((congrArg (fun p : Nat => Peanis.Analysis.Difference.value p (Peanlib.RatOrderBridge.ineg (Int.neg (Int.neg n)))) certificate.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos n)) certificate.2).trans (Peanlib.RatOrderBridge.decode n)))
    cases d with
    | ofNat d =>
      cases d with
      | zero => exact (Peanlib.RatSignedNormalizeBridge.divZero n).trans (Peanlib.RatSignedNormalizeBridge.divZero (Int.neg n)).symm
      | succ k => rfl
    | negSucc k => exact congrArg (fun z : Int => Peanlib.RatSignedNormalizeBridge.normSigned z (k+1)) nn.symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5b1372d98cb6
