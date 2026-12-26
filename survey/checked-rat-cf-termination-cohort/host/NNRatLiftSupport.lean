import NNRatOrderSupport
namespace Peanlib.NNRatLiftSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge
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
end Peanlib.NNRatLiftSupport
#print axioms Peanlib.NNRatLiftSupport.rmax
#print axioms Peanlib.NNRatLiftSupport.maxNonneg
#print axioms Peanlib.NNRatLiftSupport.nnTo
