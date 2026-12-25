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
theorem exact_8f5419262e86 : ∀ a : Int, (Peanlib.RatCoreBridge.rinv (Peanlib.RatCoreBridge.rint a)).num=Int.sign a := by
  intro a
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat a.natAbs))) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat a.natAbs))) (Peanlib.NNRatInverseSupport.nnInvGraph (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat a.natAbs)) (Peanlib.RatCoreBridge.nnNat a.natAbs).val.reduced)
  exact by
    cases a with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) (Nat.succ_pos n)))
        exact (Peanlib.RatCoreBridge.nnNumInt (Peanlib.NNRatInverseSupport.nninv (Peanlib.RatCoreBridge.nnNat (n+1)))).symm.trans (congrArg Int.ofNat e.1)
    | negSucc n =>
      change (Peanlib.RatCoreBridge.rinv (Peanlib.RatCoreBridge.rint (Int.negSucc n))).num=Int.negSucc 0
      unfold Peanlib.RatCoreBridge.rinv
      rw [dif_pos (show (Peanlib.RatCoreBridge.rint (Int.negSucc n)).num < 0 from Peanlib.RatCoreBridge.intNegative n)]
      rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_8f5419262e86
