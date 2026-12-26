import Replay
import EulerSigmaReplay
import EulerHostLogic
namespace Peanlib.EuclidEuler
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
theorem fullLaw : EulerLaw := Replay.exportedNegative
theorem sumTotal : SumTotal := by
  intro n l reject
  apply EulerSigmaReplay.exportedNegative
  intro total _
  exact total n l reject

theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n:Nat} (ev:Even n) (perf:cleanPerfect n) :
    ∃ k:Nat, cleanPrime (mersenneVal (k+1)) ∧ n=Nat.pow 2 k*mersenneVal (k+1) :=
  forward fullLaw sumTotal ev perf

theorem perfect_two_pow_mul_mersenne_of_prime (k:Nat) (pr:cleanPrime (mersenneVal (k+1))) :
    cleanPerfect (Nat.pow 2 k*mersenneVal (k+1)) :=
  (backward fullLaw ⟨k,pr,rfl⟩).2

theorem even_two_pow_mul_mersenne_of_prime (k:Nat) (pr:cleanPrime (mersenneVal (k+1))) :
    Even (Nat.pow 2 k*mersenneVal (k+1)) :=
  (backward fullLaw ⟨k,pr,rfl⟩).1

theorem ne_zero_of_prime_mersenne (k:Nat) (pr:cleanPrime (mersenneVal (k+1))) : k≠0 := by
  intro e
  cases e
  exact Nat.not_lt_of_ge (Nat.le_refl 1) (KummerVal.MathlibView.lower _ pr)

theorem even_and_perfect_iff {n:Nat} :
    Even n ∧ cleanPerfect n ↔ ∃ k:Nat, cleanPrime (mersenneVal (k+1)) ∧ n=Nat.pow 2 k*mersenneVal (k+1) :=
  characterize fullLaw sumTotal
end Peanlib.EuclidEuler
#print axioms Peanlib.EuclidEuler.fullLaw
#print axioms Peanlib.EuclidEuler.sumTotal
#print axioms Peanlib.EuclidEuler.eq_two_pow_mul_prime_mersenne_of_even_perfect
#print axioms Peanlib.EuclidEuler.perfect_two_pow_mul_mersenne_of_prime
#print axioms Peanlib.EuclidEuler.even_two_pow_mul_mersenne_of_prime
#print axioms Peanlib.EuclidEuler.ne_zero_of_prime_mersenne
#print axioms Peanlib.EuclidEuler.even_and_perfect_iff
