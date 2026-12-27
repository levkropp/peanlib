import Replay
import NNRatOrderSupport
import Mathlib.Algebra.Order.ZeroLEOne
namespace Peanlib.CloudRatZeroLEOne
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge
theorem exact : @ZeroLEOneClass Rat ⟨rzero⟩ ⟨rone⟩ Rat.instLE := ⟨(ratLeCross rzero rone).mpr ((nleIff 0 1).mp Replay.exportedNegative)⟩
#print axioms exact
end Peanlib.CloudRatZeroLEOne
