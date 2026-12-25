import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatSignedAbsSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_1bbc24550cfa : ∀ q : Rat, Peanlib.RatCoreBridge.rinv (Peanlib.RatCoreBridge.rneg q)=Peanlib.RatCoreBridge.rneg (Peanlib.RatCoreBridge.rinv q) := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos (Int.ofNat q.den)) (Peanlib.RatOrderBridge.ineg (Int.ofNat q.den)) (Peanlib.RatOrderBridge.ipos (Int.neg (Int.ofNat q.den))) (Peanlib.RatOrderBridge.ineg (Int.neg (Int.ofNat q.den))) (Peanlib.RatOrderBridge.ipos (Int.neg (Int.neg (Int.ofNat q.den)))) (Peanlib.RatOrderBridge.ineg (Int.neg (Int.neg (Int.ofNat q.den)))) (Peanlib.NNRatSignedAbsSupport.negCoords (Int.ofNat q.den)).1 (Peanlib.NNRatSignedAbsSupport.negCoords (Int.ofNat q.den)).2 (Peanlib.NNRatSignedAbsSupport.negCoords (Int.neg (Int.ofNat q.den))).1 (Peanlib.NNRatSignedAbsSupport.negCoords (Int.neg (Int.ofNat q.den))).2
  exact by
    have nn : (Int.neg (Int.neg (Int.ofNat q.den)))=(Int.ofNat q.den) := (Peanlib.RatOrderBridge.decode (Int.neg (Int.neg (Int.ofNat q.den)))).symm.trans ((congrArg (fun p : Nat => Peanis.Analysis.Difference.value p (Peanlib.RatOrderBridge.ineg (Int.neg (Int.neg (Int.ofNat q.den))))) certificate.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos (Int.ofNat q.den))) certificate.2).trans (Peanlib.RatOrderBridge.decode (Int.ofNat q.den))))
    cases e : q.num with
    | ofNat n =>
      cases n with
      | zero =>
        have z := Peanlib.RatDivisionBridge.ratZeroByNum e
        rw [z]; rfl
      | succ n =>
        have hp : 0<q.num := Eq.mpr (congrArg (fun z : Int => Int.lt 0 z) e) (Peanlib.RatCoreBridge.intNatPos n)
        have hn : (Peanlib.RatCoreBridge.rneg q).num<0 := by
          change Int.neg q.num<0
          rw [e]
          exact Peanlib.RatCoreBridge.intNegative n
        have h1 := Peanlib.RatDivisionBridge.invNeg (Peanlib.RatCoreBridge.rneg q) hn
        have h2 := Peanlib.RatDivisionBridge.invPos q hp
        exact Peanlib.RatCoreBridge.ratFields (h1.1.trans ((congrArg Int.neg h2.1).symm)) (h1.2.trans ((Peanlib.RatCoreBridge.absNeg q.num).trans h2.2.symm))
    | negSucc n =>
      have hn : q.num<0 := Eq.mpr (congrArg (fun z : Int => Int.lt z 0) e) (Peanlib.RatCoreBridge.intNegative n)
      have hp : 0<(Peanlib.RatCoreBridge.rneg q).num := by
        change 0<Int.neg q.num
        rw [e]
        exact Peanlib.RatCoreBridge.intNatPos n
      have h1 := Peanlib.RatDivisionBridge.invPos (Peanlib.RatCoreBridge.rneg q) hp
      have h2 := Peanlib.RatDivisionBridge.invNeg q hn
      exact Peanlib.RatCoreBridge.ratFields (h1.1.trans (nn.symm.trans ((congrArg Int.neg h2.1).symm))) (h1.2.trans ((Peanlib.RatCoreBridge.absNeg q.num).trans h2.2.symm))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_1bbc24550cfa
