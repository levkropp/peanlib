import Replay
import GraphHost
import Mathlib.Data.Nat.Init
namespace Peanlib.CloudAtLeastTwo
open Peanlib.Compare
theorem exact (n:Nat) [h:NeZero n] : (n+1).AtLeastTwo := ⟨(nleIff 2 (n+1)).mp (Replay.exportedNegative n h.out)⟩
#print axioms exact
end Peanlib.CloudAtLeastTwo
