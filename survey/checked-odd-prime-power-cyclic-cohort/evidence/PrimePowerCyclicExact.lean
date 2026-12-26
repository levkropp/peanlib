import PrimePowerCyclicSupport
import PrimePowerIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.PrimePowerCyclicExact
open Peanlib.PrimePowerCyclicSupport Peanlib.CyclicSupport Peanlib.ZModInt
theorem cert : PowerCycCert := Peanlib.PrimePowerIsoFormal.exportedNegative
theorem oddPowerExact (p:Nat) (hp:znatPrime p) (h2:p≠2) (n:Nat) : cleanCyclic (Nat.pow p n) := oddPowCyclic cert p hp h2 n
end Peanlib.PrimePowerCyclicExact
#print axioms Peanlib.PrimePowerCyclicExact.cert
#print axioms Peanlib.PrimePowerCyclicExact.oddPowerExact
