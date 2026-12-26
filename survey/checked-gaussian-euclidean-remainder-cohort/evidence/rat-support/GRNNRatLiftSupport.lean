import GRNNRatOrderSupport
namespace GaussianRat.GRNNRatLiftSupport
open GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge
set_option linter.deprecated false

def rmax (a b : Rat) : Rat := if rle a b then b else a
theorem maxNonneg (q : Rat) : rle rzero (rmax q rzero) := by
  unfold rmax
  split
  · rfl
  · rename_i h
    apply (ratLeCross rzero q).mpr
    rw [revCross q rzero,←revCross rzero q]
    exact Nat.le_of_not_gt (fun e => h ((ratLeCross q rzero).mpr (Nat.le_of_lt e)))

def nnTo (q : Rat) : NNQ := ⟨rmax q rzero,maxNonneg q⟩
end GaussianRat.GRNNRatLiftSupport
#print axioms GaussianRat.GRNNRatLiftSupport.rmax
#print axioms GaussianRat.GRNNRatLiftSupport.maxNonneg
#print axioms GaussianRat.GRNNRatLiftSupport.nnTo
