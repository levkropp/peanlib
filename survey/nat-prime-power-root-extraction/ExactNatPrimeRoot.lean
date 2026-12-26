import NatExponentRoot
import Mathlib.Data.Nat.Factorization.PrimePow
namespace RootExtract.NatExponent
open RootExtract.ScopeListSum
theorem certPrimeCountOne (p:Nat) (hp:factorPrime p) : permCount p (cleanPrimeFactorsList p)=1 := by
  apply Decidable.byContradiction
  intro bad
  apply RootFactorReplay.exportedNegative
  intro app rest; apply rest
  intro product rest; apply rest
  intro member rest; apply rest
  intro base rest; apply rest
  intro evenLaw rest; apply rest
  intro advance rest; apply rest
  intro terminal rest; apply rest
  intro leastPrime rest; apply rest
  intro occurs rest; apply rest
  intro cancel rest; apply rest
  intro total rest; apply rest
  intro unique rest; apply rest
  intro next sorted
  have e := factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp 1
  rw [powOneCF] at e
  exact bad ((congrArg (permCount p) e).trans (replicateCountSelf p 1))
theorem primeRootExact : ∀ {p a m n:Nat}, factorPrime p → n≠0 → Nat.pow p m=Nat.pow a n → ∃ k:Nat, a=Nat.pow p k := by
  intro p a m n hp hn h
  have pp : 1<p:=factorPrimeLower p hp
  have pn : p≠0:=fun e=>Nat.not_lt_zero 1 (e ▸ pp)
  have np:=nPosNe n hn
  have ha : a≠0:=fun e=>powPosNe p m pn (h.trans (e ▸ zeroPowCF n np))
  let k := permCount p (cleanPrimeFactorsList a)
  have mu : m*1=n*k := by
    have e := (certCountPow p p m pn).symm.trans ((congrArg (fun u=>permCount p (cleanPrimeFactorsList u)) h).trans (certCountPow a p n ha))
    rw [certPrimeCountOne p hp] at e
    exact e
  have me : m=k*n := (Nat.mul_one m).symm.trans (mu.trans (Nat.mul_comm _ _))
  have e : Nat.pow (Nat.pow p k) n = Nat.pow a n := (nPowMulExp p k n).trans ((congrArg (Nat.pow p) me.symm).trans h)
  exact ⟨k,powInjectiveCF a (Nat.pow p k) n np e.symm⟩
end RootExtract.NatExponent
#print axioms RootExtract.NatExponent.primeRootExact
