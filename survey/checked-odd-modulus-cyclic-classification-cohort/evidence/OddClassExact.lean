import CyclicOddClassificationSupport
import OddClassIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.OddClassExact
open Peanlib.CyclicOddClassificationSupport Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt
theorem cert : Cert := Peanlib.OddClassIsoFormal.exportedNegative
theorem exactSource {n:Nat} (hn:cleanOdd n) : cleanCyclic n ↔ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ n=Nat.pow p k := oddIff cert hn
end Peanlib.OddClassExact
#print axioms Peanlib.OddClassExact.cert
#print axioms Peanlib.OddClassExact.exactSource
