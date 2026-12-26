import QuadraticHost
import JacobiFactorProductLinked
import JacobiFactorPrimeLinked
namespace Peanlib.ScopeListSum
theorem factorProduct : ∀ {n : Nat}, n≠0 → Peanlib.ScopeListSum.prodNat (Peanlib.ScopeListSum.cleanPrimeFactorsList n)=n := by
  intro n hn
  apply Decidable.byContradiction
  intro bad
  apply JacobiFactorProductLinked.exportedNegative
  intro app claim
  exact bad (cleanFactorsProductValue app claim n hn)

theorem factorMemberPrime : ∀ {n p : Nat}, p∈Peanlib.ScopeListSum.cleanPrimeFactorsList n → Peanlib.ScopeListSum.factorPrime p := by
  intro n p h
  constructor
  · intro u
    apply JacobiFactorPrimeLinked.exportedNegative
    intro app rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal member
    exact (factorPrimeMemberValue app base evenLaw advance terminal member h).not_isUnit u
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((factorUnitOne a).mpr ha)
    · apply Or.inr
      apply (factorUnitOne b).mpr
      apply Decidable.byContradiction
      intro nb
      apply JacobiFactorPrimeLinked.exportedNegative
      intro app rest
      apply rest
      intro base rest
      apply rest
      intro evenLaw rest
      apply rest
      intro advance rest
      apply rest
      intro terminal member
      cases (factorPrimeMemberValue app base evenLaw advance terminal member h).isUnit_or_isUnit e with
      | inl u => exact ha ((factorUnitOne a).mp u)
      | inr u => exact nb ((factorUnitOne b).mp u)
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.factorProduct
#print axioms Peanlib.ScopeListSum.factorMemberPrime
