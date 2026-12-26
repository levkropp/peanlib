import CyclicTwoPowSupport
import CyclicTwoPowReplay
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicTwoPowExact
open Peanlib.CyclicSupport Peanlib.CyclicTwoPowSupport
theorem cert : BadCert := CyclicTwoPowPA.Replay.exportedNegative
theorem exactSource (n:Nat) : cleanCyclic (Nat.pow 2 n) ↔ n≤2 := twoPowCF cert n
end Peanlib.CyclicTwoPowExact
#print axioms Peanlib.CyclicTwoPowExact.cert
#print axioms Peanlib.CyclicTwoPowExact.exactSource
