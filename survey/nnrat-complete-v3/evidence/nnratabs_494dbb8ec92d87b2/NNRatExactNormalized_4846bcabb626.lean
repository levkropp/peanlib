import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4846bcabb626 : ∀ (q : Peanlib.RatCoreBridge.NNQ), Peanlib.NNRatLiftSupport.rmax q.val (Peanlib.RatCoreBridge.rneg q.val) = q.val := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.denPos q.val)
  exact by
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h
      have hn : (Peanlib.RatCoreBridge.rneg q.val).num = Int.neg (Int.ofNat (Peanlib.RatCoreBridge.nnnum q)) := congrArg Int.neg (Peanlib.RatCoreBridge.nnNumInt q).symm
      have ip : Peanlib.RatOrderBridge.ipos (Peanlib.RatCoreBridge.rneg q.val).num=0 := by rw [hn]; cases (Peanlib.RatCoreBridge.nnnum q) <;> rfl
      have ine : Peanlib.RatOrderBridge.ineg (Peanlib.RatCoreBridge.rneg q.val).num=(Peanlib.RatCoreBridge.nnnum q) := by rw [hn]; cases (Peanlib.RatCoreBridge.nnnum q) <;> rfl
      have k := (Peanlib.RatOrderBridge.ratLeCross q.val (Peanlib.RatCoreBridge.rneg q.val)).mp h
      unfold Peanlib.RatOrderBridge.crossLeft Peanlib.RatOrderBridge.crossRight at k
      rw [Peanlib.RatOrderBridge.nnPosCoord q,Peanlib.RatOrderBridge.nnNegCoord q,ip,ine] at k
      change (Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q)+(Peanlib.RatCoreBridge.nnnum q)*(Peanlib.RatCoreBridge.nnden q) ≤ 0*(Peanlib.RatCoreBridge.nnden q)+0*(Peanlib.RatCoreBridge.nnden q) at k
      rw [Nat.zero_mul] at k
      have e : q.val.num=0 := (Peanlib.RatCoreBridge.nnNumInt q).symm.trans (congrArg Int.ofNat (certificate k))
      exact Peanlib.RatCoreBridge.ratFields ((congrArg Int.neg e).trans e.symm) rfl
    · rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4846bcabb626
