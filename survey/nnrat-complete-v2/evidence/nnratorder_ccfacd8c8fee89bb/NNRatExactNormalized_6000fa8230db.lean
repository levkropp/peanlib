import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6000fa8230db : ∀ (a b : Peanlib.RatCoreBridge.NNQ), (if Peanlib.RatCoreBridge.rle a.val b.val then b.val else a.val) = if Peanlib.RatCoreBridge.rle a.val b.val then b.val else a.val := by
  intro a b
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a) (Peanlib.RatCoreBridge.nnnum b) (Peanlib.RatCoreBridge.nnden b)
  exact by
    split
    · rename_i h; exact (Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt b).symm.trans ((congrArg Int.ofNat certificate.2.1).trans (Peanlib.RatCoreBridge.nnNumInt b))) certificate.2.2)
    · rename_i h; exact (Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt a).symm.trans ((congrArg Int.ofNat certificate.1.1).trans (Peanlib.RatCoreBridge.nnNumInt a))) certificate.1.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_6000fa8230db
