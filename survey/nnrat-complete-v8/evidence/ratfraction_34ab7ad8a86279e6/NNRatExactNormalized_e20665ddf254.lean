import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import RatSignedFractionSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_e20665ddf254 : ∀ (a : Int) (b : Nat), Peanlib.RatCoreBridge.rinv (Peanlib.RatSignedNormalizeBridge.normSigned a b)=Peanlib.RatSignedNormalizeBridge.divSigned (Int.ofNat b) a := by
  intro a b
  have certificate := Replay.arithmetic 
  exact by
    let q := Peanlib.RatCoreBridge.rinv (Peanlib.RatSignedNormalizeBridge.normSigned a b)
    have h := Peanlib.RatProductBridge.productNorm certificate.1 Peanlib.RatCoreBridge.rone q
    change Peanlib.RatProductBridge.rmul certificate.1 Peanlib.RatCoreBridge.rone q=Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul 1 q.num) (1*q.den) at h
    rw [show Int.mul 1 q.num=q.num from Int.one_mul _,Nat.one_mul] at h
    have id : Peanlib.RatProductBridge.rmul certificate.1 Peanlib.RatCoreBridge.rone q=q := h.trans (Peanlib.RatSignedNormalizeBridge.normSignedCoprime q.num q.den q.den_nz q.reduced)
    have e : q=Peanlib.RatDivisionBridge.rdiv certificate.1 (Peanlib.RatSignedNormalizeBridge.divSigned 1 1) (Peanlib.RatSignedNormalizeBridge.divSigned a (Int.ofNat b)) := id.symm
    exact e.trans ((Peanlib.RatSignedFractionSupport.divRaw certificate.1 certificate.2 1 1 a (Int.ofNat b)).trans (congrArg₂ Peanlib.RatSignedNormalizeBridge.divSigned (show Int.mul 1 (Int.ofNat b)=Int.ofNat b from Int.one_mul _) (show Int.mul 1 a=a from Int.one_mul _)))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_e20665ddf254
