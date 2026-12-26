import CyclicFourMulSupport
import FourCyclicIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.FourMulExact
open Peanlib.CyclicFourMulSupport Peanlib.CyclicSupport
theorem cert : Cert := Peanlib.FourCyclicIsoFormal.exportedNegative
theorem exactSource (n:Nat) : cleanCyclic (4*n) ↔ n=0 ∨ n=1 := fourMul cert n
end Peanlib.FourMulExact
#print axioms Peanlib.FourMulExact.cert
#print axioms Peanlib.FourMulExact.exactSource
