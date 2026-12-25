import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4f93f492205d : ∀ (a b : Rat), (Peanlib.RatProductBridge.rmul Replay.arithmetic a b).den ∣ a.den*b.den := by
  intro a b
  have certificate := Replay.arithmetic 
  exact by
    have h := Peanlib.RatProductBridge.productNorm certificate a b
    have hp : 0<a.den*b.den := Nat.mul_pos (Peanlib.RatCoreBridge.denPos a) (Peanlib.RatCoreBridge.denPos b)
    have hd : a.den*b.den≠0 := fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e) hp)
    have sc := Peanlib.RatSignedNormalizeBridge.normScale (Int.mul a.num b.num) (a.den*b.den) hd
    exact (Peanlib.Compare.dvdIff _ _).mp ⟨Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den), (Nat.mul_comm _ _).trans ((congrArg (fun q : Rat => Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den)*q.den) h).trans sc.2.2)⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4f93f492205d
