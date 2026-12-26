import CyclicCompositeSupport
import CompositeCyclicIsoCompositeCyclicFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.CompositeCyclicExact
open Peanlib.CyclicCompositeSupport Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport
theorem cert : Cert := Peanlib.CompositeCyclicIsoCompositeCyclicFormal.exportedNegative
theorem exactSource (m n:Nat) (hm:cleanOdd m) (hm1:m≠1) (hn:cleanOdd n) (hn1:n≠1) (hmn:Nat.Coprime m n) : ¬ cleanCyclic (m*n) := oddProduct cert m n hm hm1 hn hn1 hmn
end Peanlib.CompositeCyclicExact
#print axioms Peanlib.CompositeCyclicExact.cert
#print axioms Peanlib.CompositeCyclicExact.exactSource
