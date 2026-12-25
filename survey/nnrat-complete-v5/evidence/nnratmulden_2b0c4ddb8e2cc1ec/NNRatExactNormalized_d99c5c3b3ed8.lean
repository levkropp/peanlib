import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_d99c5c3b3ed8 : ∀ q : Rat, Peanlib.RatProductBridge.rmul Replay.arithmetic.1 (Peanlib.RatCoreBridge.rnat q.den) q = Peanlib.RatCoreBridge.rint q.num := by
  intro q
  have certificate := Replay.arithmetic 
  exact by
    have h := Peanlib.RatProductBridge.productNorm certificate.1 (Peanlib.RatCoreBridge.rnat q.den) q
    have scale := Peanlib.RatSignedNormalizeBridge.normAbsScale (Int.mul q.num (Int.ofNat q.den)) q.den q.den_nz
    have scaleInt := Peanlib.RatSignedNormalizeBridge.normScale (Int.mul q.num (Int.ofNat q.den)) q.den q.den_nz
    have ha : (Int.mul q.num (Int.ofNat q.den)).natAbs = q.num.natAbs*q.den := Peanlib.RatSignedNormalizeBridge.absMul q.num (Int.ofNat q.den)
    rw [ha] at scale
    have e := certificate.2 q.num.natAbs q.den (Nat.gcd (q.num.natAbs*q.den) q.den) (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den).num.natAbs (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den).den (Peanlib.SubgraphSupport.gcdGraph (q.num.natAbs*q.den) q.den) (Peanlib.RatCoreBridge.denPos q) scale.2.1 scale.2.2
    have eg2 : Nat.gcd (q.num.natAbs*q.den) q.den=q.den := (Nat.mul_one _).symm.trans ((congrArg (fun x : Nat => Nat.gcd (q.num.natAbs*q.den) q.den*x) e.2).symm.trans scale.2.2)
    have eg : (Nat.gcd (Int.mul q.num (Int.ofNat q.den)).natAbs q.den)=q.den := (congrArg (fun w : Nat => Nat.gcd w q.den) ha).trans eg2
    have hn : (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den).num=q.num := Peanlib.RatProductBridge.intCancelPos (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den).num q.num q.den (Peanlib.RatCoreBridge.denPos q) ((congrArg (fun w : Nat => Int.mul (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den).num (Int.ofNat w)) eg).symm.trans scaleInt.2.1)
    exact (h.trans ((congrArg (fun x : Int => Peanlib.RatSignedNormalizeBridge.normSigned x (1*q.den)) (Peanlib.RatSignedNormalizeBridge.intMulComm (Int.ofNat q.den) q.num)).trans (congrArg (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den))) (Nat.one_mul q.den)))).trans (show (Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul q.num (Int.ofNat q.den)) q.den) = Peanlib.RatCoreBridge.rint q.num from Peanlib.RatCoreBridge.ratFields hn e.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_d99c5c3b3ed8
