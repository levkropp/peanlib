import GraphSupport
import Arithmetic
import NNRatCoreSupport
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
theorem exact_dd5174cfdf50 : ∀ (n : Nat) [h : Nat.AtLeastTwo n], (Peanlib.RatCoreBridge.rinv (Peanlib.RatCoreBridge.rnat n)).num=1 := by
  intro n h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat n))) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat n))) (Peanlib.NNRatInverseSupport.nnInvGraph (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnNat n).val.reduced)
  exact by
    have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h.prop)))
    exact (Peanlib.RatCoreBridge.nnNumInt (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat n))).symm.trans (congrArg Int.ofNat e.1)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_dd5174cfdf50
