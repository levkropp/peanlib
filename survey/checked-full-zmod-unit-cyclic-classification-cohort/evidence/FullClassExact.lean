import CyclicFullClassificationSupport
import FullClassIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.FullClassExact
open Peanlib.CyclicFullClassificationSupport Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt
theorem cert : Cert := Peanlib.FullClassIsoFormal.exportedNegative
theorem exactSource (n:Nat) : cleanCyclic n ↔ n=0 ∨ n=1 ∨ n=2 ∨ n=4 ∨ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ 1≤k ∧ (n=Nat.pow p k ∨ n=2*Nat.pow p k) := fullIff cert n
end Peanlib.FullClassExact
#print axioms Peanlib.FullClassExact.cert
#print axioms Peanlib.FullClassExact.exactSource
