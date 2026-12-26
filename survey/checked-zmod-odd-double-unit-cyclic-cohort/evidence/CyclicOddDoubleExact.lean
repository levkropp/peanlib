import CyclicOddDoubleSupport
import CyclicOddDoubleReplay
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicOddDoubleExact
open Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport
theorem cert : FullCert := CyclicOddDoublePA.Replay.exportedNegative
theorem exactSource (n:Nat) (hn:cleanOdd n) : cleanCyclic (2*n) ↔ cleanCyclic n := doubleCF cert n hn
end Peanlib.CyclicOddDoubleExact
#print axioms Peanlib.CyclicOddDoubleExact.cert
#print axioms Peanlib.CyclicOddDoubleExact.exactSource
