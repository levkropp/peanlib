import BertrandUpperFormal
import BertrandUpperBase
import Mathlib.NumberTheory.Bertrand
namespace Peanlib.BertrandUpperExact
open Peanlib.BertrandExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullUpperLaw : UpperLaw := BertrandUpperFormal.exportedNegative
theorem centralBinom_le_of_no_bertrand_prime (n:Nat) (hn:2<n)
    (no : ∀ p:Nat, cleanPrime p → n<p → 2*n<p) :
    cleanChoose (2*n) n ≤ Nat.pow (2*n) (Nat.sqrt (2*n)) * Nat.pow 4 (2*n/3) := upperGraph fullUpperLaw n hn no
end Peanlib.BertrandUpperExact
#print axioms Peanlib.BertrandUpperExact.fullUpperLaw
#print axioms Peanlib.BertrandUpperExact.centralBinom_le_of_no_bertrand_prime
