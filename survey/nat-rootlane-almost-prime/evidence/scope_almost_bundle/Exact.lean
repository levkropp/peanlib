import Replay
import AlmostSupport
namespace Peanlib.ScopeListSum
theorem digits_exact_zero_iff : ∀ {n : Nat}, (Peanlib.ScopeListSum.primeCard n=0 ↔ n=0 ∨ n=1) := by
  intro n
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro card extra; apply card
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro z rest
    apply rest
    intro o rest
    apply rest
    intro q reflLaw
    exact bad ((factorCardZeroIff z o q n).mp h)
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro card extra; apply card
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro z rest
    apply rest
    intro o rest
    apply rest
    intro q reflLaw
    exact bad ((factorCardZeroIff z o q n).mpr h)
end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
theorem digits_exact_prime_iff : ∀ {n : Nat}, (Peanlib.ScopeListSum.primeCard n=1 ↔ Peanlib.ScopeListSum.factorPrime n) := by
  intro n
  constructor
  · intro h
    let : Decidable (factorPrime n) := Peanlib.FactorizationView.primeDecision n
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro card extra; apply card
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro z rest
    apply rest
    intro o rest
    apply rest
    intro q reflLaw
    exact bad (factorPrimeOfCardOne app product base evenLaw advance terminal leastPrime z n h)
  · intro hp
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro card extra; apply card
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro z rest
    apply rest
    intro o rest
    apply rest
    intro q reflLaw
    exact bad (factorCardPrimeOne app product base evenLaw advance terminal leastPrime occurs cancel n hp)
end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
theorem digits_exact_mul : ∀ {m n : Nat}, m≠0 → n≠0 → Peanlib.ScopeListSum.primeCard (m*n)=Peanlib.ScopeListSum.primeCard m+Peanlib.ScopeListSum.primeCard n := by
  intro m n hm hn
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro card extra; apply card
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro z rest
  apply rest
  intro o rest
  apply rest
  intro q reflLaw
  exact bad (factorCardMul app product base evenLaw advance terminal leastPrime occurs cancel m n hm hn)
end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
theorem digits_exact_prime_pow : ∀ {p k : Nat}, Peanlib.ScopeListSum.factorPrime p → Peanlib.ScopeListSum.primeCard (Nat.pow p k)=k := by
  intro p k hp
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro card extra; apply card
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro z rest
  apply rest
  intro o rest
  apply rest
  intro q reflLaw
  exact bad ((congrArg List.length (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp k)).trans (replicateLenClean k p))
end Peanlib.ScopeListSum

namespace Peanlib.AlmostExact
open Peanlib.Compare Peanlib.ScopeListSum
abbrev Almost (k n:Nat) := n≠0 ∧ primeCard n=k
abbrev AtMost (k n:Nat) := n≠0 ∧ primeCard n≤k
theorem almostZero : ∀ {n:Nat}, Almost 0 n ↔ n=1 := by
  intro n
  constructor
  · intro h; exact (digits_exact_zero_iff.mp h.2).elim (fun e=>False.elim (h.1 e)) id
  · intro h; subst n; exact ⟨fun e=>Nat.noConfusion e,digits_exact_zero_iff.mpr (Or.inr rfl)⟩
theorem primeNonzero (p:Nat) (hp:factorPrime p) : p≠0 := Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp))
theorem almostOne : ∀ {n:Nat}, Almost 1 n ↔ factorPrime n := by
  intro n
  exact ⟨fun h=>digits_exact_prime_iff.mp h.2,fun h=>⟨primeNonzero n h,digits_exact_prime_iff.mpr h⟩⟩
theorem primeOne : ∀ {p:Nat}, factorPrime p → Almost 1 p := fun h=>almostOne.mpr h
theorem multNonzero {m n:Nat} (hm:m≠0) (hn:n≠0) : m*n≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_ne_zero hm) (Nat.zero_lt_of_ne_zero hn))
theorem almostMul : ∀ {k l m n:Nat}, Almost k m → Almost l n → Almost (k+l) (m*n) := by
  intro k l m n hm hn
  exact ⟨multNonzero hm.1 hn.1,(digits_exact_mul hm.1 hn.1).trans (congrArg₂ Nat.add hm.2 hn.2)⟩
theorem atMostMul : ∀ {k l m n:Nat}, AtMost k m → AtMost l n → AtMost (k+l) (m*n) := by
  intro k l m n hm hn
  exact ⟨multNonzero hm.1 hn.1,Eq.mpr (congrArg (fun c=>c≤k+l) (digits_exact_mul hm.1 hn.1)) (Nat.add_le_add hm.2 hn.2)⟩
theorem almostAtMost : ∀ {k l n:Nat}, Almost k n → k≤l → AtMost l n := by
  intro k l n h hkl
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro card law
  exact deny ((nAndIff Iff.rfl (nLeIff _ _)).mp (law n (primeCard n) k l h.1 h.2 ((nLeIff _ _).mpr hkl)))
theorem primeMulTwo : ∀ {p q:Nat}, factorPrime p → factorPrime q → Almost 2 (p*q) := fun hp hq=>almostMul (primeOne hp) (primeOne hq)
theorem primeSqTwo : ∀ {p:Nat}, factorPrime p → Almost 2 (Nat.pow p 2) := by
  intro p hp
  exact ⟨multNonzero (multNonzero (fun e=>Nat.noConfusion e) (primeNonzero p hp)) (primeNonzero p hp),digits_exact_prime_pow hp⟩
end Peanlib.AlmostExact
#print axioms Peanlib.AlmostExact.almostZero
#print axioms Peanlib.AlmostExact.almostOne
#print axioms Peanlib.AlmostExact.primeOne
#print axioms Peanlib.AlmostExact.almostMul
#print axioms Peanlib.AlmostExact.atMostMul
#print axioms Peanlib.AlmostExact.almostAtMost
#print axioms Peanlib.AlmostExact.primeMulTwo
#print axioms Peanlib.AlmostExact.primeSqTwo
