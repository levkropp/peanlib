import LucasSupport
import LucasReplay
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.LucasExact
open Peanlib.ZModInt Peanlib.ZModBridge Peanlib.LucasSupport
theorem cert : Cert := LucasPA.Replay.exportedNegative
theorem exactSource (p:Nat) (a:ZMod p) (ha:zpow p (p-1) a=zone p)
  (hd:∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p) : znatPrime p :=
  lucasCF cert p a ha hd
end Peanlib.LucasExact
#print axioms Peanlib.LucasExact.cert
#print axioms Peanlib.LucasExact.exactSource
