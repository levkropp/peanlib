import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_bd3d9f2940cb : ∀ (q : Peanlib.RatCoreBridge.NNQ), Int.ofNat (Rat.floor q.val).toNat = Rat.floor q.val := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) ((Peanlib.RatCoreBridge.nnnum q)/(Peanlib.RatCoreBridge.nnden q)) (Peanlib.SubgraphSupport.divGraph (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q))
  exact by
    have calcFloor : Rat.floor q.val = Int.ofNat ((Peanlib.RatCoreBridge.nnnum q)/(Peanlib.RatCoreBridge.nnden q)) := by
      unfold Rat.floor
      split
      · rename_i h
        exact (Peanlib.RatCoreBridge.nnNumInt q).symm.trans (congrArg Int.ofNat (certificate h).symm)
      · rw [← Peanlib.RatCoreBridge.nnNumInt q]; rfl
    exact (congrArg Int.ofNat (congrArg Int.toNat calcFloor)).trans calcFloor.symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_bd3d9f2940cb
