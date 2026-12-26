import PrimitiveRootSupport
import PrimitiveRootIsoPrimitiveRootFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.PrimitiveRootExact
open Peanlib.PrimitiveRootSupport Peanlib.CyclicSupport Peanlib.ZModInt Peanlib.ZModBridge
theorem cert : FullCert := Peanlib.PrimitiveRootIsoPrimitiveRootFormal.exportedNegative
theorem cyclicPrime {p:Nat} (hp:znatPrime p) : cleanCyclic p := PrimitiveRootSupport.cyclicPrime cert hp
theorem lucasReverse (p:Nat) (hp:znatPrime p) : (∃ a:ZMod p,zpow p (p-1) a=zone p∧∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p) := PrimitiveRootSupport.lucasReverse cert p hp
theorem lucasIff (p:Nat) : znatPrime p ↔ (∃ a:ZMod p,zpow p (p-1) a=zone p∧∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p) := PrimitiveRootSupport.lucasIff cert p
end Peanlib.PrimitiveRootExact
#print axioms Peanlib.PrimitiveRootExact.cert
#print axioms Peanlib.PrimitiveRootExact.cyclicPrime
#print axioms Peanlib.PrimitiveRootExact.lucasReverse
#print axioms Peanlib.PrimitiveRootExact.lucasIff
