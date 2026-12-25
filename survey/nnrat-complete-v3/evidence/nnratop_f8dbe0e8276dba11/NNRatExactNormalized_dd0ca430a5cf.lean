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
theorem exact_dd0ca430a5cf : ∀ (p q : Peanlib.RatCoreBridge.NNQ), Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic p q = Peanlib.RatNormalizeBridge.nnDivNat (Peanlib.RatCoreBridge.nnnum p*Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnden p*Peanlib.RatCoreBridge.nnnum q) := by
  intro p q
  have certificate := Replay.arithmetic 
  exact by
    apply Subtype.ext
    have e1 := congrArg (fun z : Int => Peanlib.RatSignedNormalizeBridge.divSigned (Int.mul z (Int.ofNat q.val.den)) (Int.mul (Int.ofNat p.val.den) q.val.num)) (Peanlib.RatCoreBridge.nnNumInt p).symm
    have e2 := congrArg (fun z : Int => Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat (Peanlib.RatCoreBridge.nnnum p*Peanlib.RatCoreBridge.nnden q)) (Int.mul (Int.ofNat p.val.den) z)) (Peanlib.RatCoreBridge.nnNumInt q).symm
    exact ((Peanlib.RatDivisionBridge.rdivFormula certificate p.val q.val).trans (e1.trans e2)).trans (Peanlib.NNRatDivisionExtras.normSignedNat (Peanlib.RatCoreBridge.nnnum p*Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.nnden p*Peanlib.RatCoreBridge.nnnum q))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_dd0ca430a5cf
