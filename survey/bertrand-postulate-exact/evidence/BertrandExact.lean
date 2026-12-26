import BertrandFormal
import BertrandConclusionBase
import Mathlib.NumberTheory.Bertrand
namespace Peanlib.BertrandExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullLaw : BertrandLaw := BertrandFormal.exportedNegative
theorem exists_prime_lt_and_le_two_mul (n:Nat) (hn:n≠0):
    ∃ p, cleanPrime p ∧ n<p ∧ p≤2*n := ofGraph fullLaw n hn
theorem exists_prime_lt_and_le_two_mul_eventually (n:Nat) (hn:512≤n):
    ∃ p, cleanPrime p ∧ n<p ∧ p≤2*n :=
  exists_prime_lt_and_le_two_mul n (fun h => Nat.not_succ_le_zero 511 (h ▸ hn))
theorem bertrand (n:Nat) (hn:n≠0):
    ∃ p, cleanPrime p ∧ n<p ∧ p≤2*n := exists_prime_lt_and_le_two_mul n hn
end Peanlib.BertrandExact
#print axioms Peanlib.BertrandExact.fullLaw
#print axioms Peanlib.BertrandExact.exists_prime_lt_and_le_two_mul
#print axioms Peanlib.BertrandExact.exists_prime_lt_and_le_two_mul_eventually
#print axioms Peanlib.BertrandExact.bertrand
