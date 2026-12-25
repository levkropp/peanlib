import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_7549d9b53b58 : ∀ {a : Int}, Int.lt 0 a → (Peanlib.RatCoreBridge.rinv (Peanlib.RatCoreBridge.rint a)).num=1 := by
  intro a h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat a.natAbs))) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat a.natAbs))) (Peanlib.NNRatInverseSupport.nnInvGraph (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnNat a.natAbs).val.reduced)
  exact by
    cases a with
    | ofNat n =>
      have hp := ((Peanlib.RatOrderBridge.signedLt 0 (Int.ofNat n)).mp h)
      change 0+0 < 0+n at hp
      rw [Nat.zero_add, Nat.zero_add] at hp
      have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) hp))
      exact (Peanlib.RatCoreBridge.nnNumInt (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat n))).symm.trans (congrArg Int.ofNat e.1)
    | negSucc k => exact False.elim (Peanlib.RatOrderBridge.intNegNotPositive k h)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_7549d9b53b58
