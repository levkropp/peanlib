import ArithLcm
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace Peanlib.ArithPrimeFold
open Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm
universe u

theorem certFactorPermMul (a b : Nat) (ha : a≠0) (hb : b≠0) : (cleanPrimeFactorsList (a*b)).Perm (cleanPrimeFactorsList a++cleanPrimeFactorsList b) := by
  -- The underlying finite arithmetic result is exact list permutation,
  -- which is decidable by the certified finite count relation.
  apply permCountComplete
  intro p
  apply Decidable.byContradiction
  intro bad
  apply OldProjection.exportedNegative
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
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (permCountPerm (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb) p)

theorem certMemberDvd {n p : Nat} (h : p∈cleanPrimeFactorsList n) : p∣n := by
  apply (Peanlib.Compare.nDvdIff _ _).mp
  intro reject
  apply OldProjection.exportedNegative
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
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact (Peanlib.Compare.nDvdIff _ _).mpr (factorMemberDvdValue app product member h) reject

theorem ndAppend {l r : List Nat} (ndL : l.Nodup) (ndR : r.Nodup) (disj : ∀ p∈l,p∉r) : (l++r).Nodup := by
  induction l with
  | nil => exact ndR
  | cons a l ih =>
    have pair := ndPair ndL
    apply List.Pairwise.cons
    · intro b hb e
      cases appendMemCF.mp hb with
      | inl h => exact pair.1 (e.symm ▸ h)
      | inr h => exact disj a (.head _) (e.symm ▸ h)
    · exact ih pair.2 (fun p hp=>disj p (.tail _ hp))

theorem factorDisjoint (a b : Nat) (h : Nat.Coprime a b) : ∀ p∈(cleanPrimeFactorsList a).dedup,p∉(cleanPrimeFactorsList b).dedup := by
  intro p ha hb
  have h1 := (factorDedupMem _ _).mp ha
  have h2 := (factorDedupMem _ _).mp hb
  have e := (Peanlib.Compare.nCoprimeIff _ _).mpr h p ((Peanlib.Compare.nDvdIff _ _).mpr (certMemberDvd h1)) ((Peanlib.Compare.nDvdIff _ _).mpr (certMemberDvd h2))
  exact Nat.ne_of_gt (factorPrimeLower p (certPrimeMem h1)) e

theorem factorSetMembership (a b p : Nat) (ha : a≠0) (hb : b≠0) :
    p∈(cleanPrimeFactorsList (a*b)).dedup ↔ p∈((cleanPrimeFactorsList a).dedup++(cleanPrimeFactorsList b).dedup) := by
  let hp := certFactorPermMul a b ha hb
  constructor
  · intro hm
    cases appendMemCF.mp (permMemValue hp ((factorDedupMem _ _).mp hm)) with
    | inl h=>exact appendMemCF.mpr (.inl ((factorDedupMem _ _).mpr h))
    | inr h=>exact appendMemCF.mpr (.inr ((factorDedupMem _ _).mpr h))
  · intro hm
    apply (factorDedupMem _ _).mpr
    apply permMemValue hp.symm
    cases appendMemCF.mp hm with
    | inl h=>exact appendMemCF.mpr (.inl ((factorDedupMem _ _).mp h))
    | inr h=>exact appendMemCF.mpr (.inr ((factorDedupMem _ _).mp h))

theorem foldAppend {R : Type u} [CommMonoid R] (w : Nat→R) (l r : List Nat) : foldCF w (l++r)=foldCF w l*foldCF w r := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons a l ih=>
    change w a*foldCF w (l++r)=(w a*foldCF w l)*foldCF w r
    exact (congrArg (w a * ·) ih).trans (mul_assoc _ _ _).symm

theorem factorSetFoldMul {R : Type u} [CommMonoid R] (f : Nat→R) (a b : Nat) (ha : a≠0) (hb : b≠0) (h : Nat.Coprime a b) :
    foldCF f (cleanPrimeFactorsList (a*b)).dedup=foldCF f (cleanPrimeFactorsList a).dedup*foldCF f (cleanPrimeFactorsList b).dedup := by
  let s := (cleanPrimeFactorsList (a*b)).dedup
  let r := (cleanPrimeFactorsList a).dedup++(cleanPrimeFactorsList b).dedup
  have eq := foldInclude f r s (ndAppend (factorDedupNodup _) (factorDedupNodup _) (factorDisjoint a b h)) (factorDedupNodup _)
    (fun p hp=>(factorSetMembership a b p ha hb).mpr hp) (fun p hp hn=>False.elim (hn ((factorSetMembership a b p ha hb).mp hp)))
  exact eq.trans (foldAppend f _ _)

def primeFoldCF {R : Type u} [CommMonoidWithZero R] (f : Nat→R) : @ZeroHom Nat R ⟨0⟩ inferInstance :=
  ⟨fun n=>if n=0 then 0 else foldCF f (cleanPrimeFactorsList n).dedup,rfl⟩

theorem exactPrimeFoldMult {R : Type u} [CommMonoidWithZero R] (f : Nat→R) : MultCF (primeFoldCF f) := by
  constructor
  · change (if 1=0 then 0 else foldCF f (cleanPrimeFactorsList 1).dedup)=1
    rw [if_neg (Nat.ne_of_gt Nat.zero_lt_one),cleanFactorsOne]
    rfl
  · intro a b h
    have cop : Nat.Coprime a b := h
    by_cases ha : a=0
    · subst a
      rw [Nat.zero_mul,(primeFoldCF f).map_zero',zero_mul]
    by_cases hb : b=0
    · subst b
      rw [Nat.mul_zero,(primeFoldCF f).map_zero',mul_zero]
    have hab : a*b≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
    change (if a*b=0 then 0 else foldCF f (cleanPrimeFactorsList (a*b)).dedup)=(if a=0 then 0 else foldCF f (cleanPrimeFactorsList a).dedup)*(if b=0 then 0 else foldCF f (cleanPrimeFactorsList b).dedup)
    rw [if_neg hab,if_neg ha,if_neg hb]
    exact factorSetFoldMul f a b ha hb cop
end Peanlib.ArithPrimeFold
#print axioms Peanlib.ArithPrimeFold.exactPrimeFoldMult

