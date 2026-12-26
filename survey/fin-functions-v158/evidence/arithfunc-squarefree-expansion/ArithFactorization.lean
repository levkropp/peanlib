import FiniteExact
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Defs
namespace Peanlib.ArithFactorization
open Peanlib.ScopeListSum
universe u

def expand (e : Nat → Nat) : List Nat → List Nat
| [] => []
| p::ps => List.replicate (e p) p ++ expand e ps

theorem appendMemCF {x : Nat} {l r : List Nat} : x ∈ l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun z => nomatch z) id⟩
  | cons a l ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ h => exact (ih.mp h).elim (fun z => .inl (.tail _ z)) Or.inr
    · intro h
      cases h with
      | inl h =>
        cases h with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih.mpr (.inl h))
      | inr h => exact .tail _ (ih.mpr (.inr h))

theorem expandMem {e : Nat → Nat} {s : List Nat} {q : Nat} (h : q ∈ expand e s) : q ∈ s := by
  induction s with
  | nil => nomatch h
  | cons p ps ih =>
    cases appendMemCF.mp h with
    | inl h =>
      have eq := replicateMemValue h
      exact eq ▸ List.Mem.head ps
    | inr h => exact List.Mem.tail _ (ih h)

theorem expandProd (e : Nat → Nat) (s : List Nat) :
    prodNat (expand e s) = prodNat (s.map (fun p => Nat.pow p (e p))) := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    change prodNat (List.replicate (e p) p ++ expand e ps) = Nat.pow p (e p) * prodNat (ps.map (fun p => Nat.pow p (e p)))
    rw [prodAppendClean,prodReplicateClean,ih]

theorem powPositiveCF (p k : Nat) (hp : 0<p) : 0 < Nat.pow p k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih hp

theorem dvdTransCF {a b c : Nat} (ab : a∣b) (bc : b∣c) : a∣c := by
  obtain ⟨u,hu⟩ := ab
  obtain ⟨v,hv⟩ := bc
  exact ⟨u*v,hv.trans ((congrArg (·*v) hu).trans (Peanlib.ScopeListSum.mulAssoc _ _ _))⟩
theorem blockCoprimeRaw (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (p : Nat) (s : List Nat) (e : Nat → Nat)
    (hp : factorPrime p) (allp : ∀ q∈s, factorPrime q) (notmem : p∉s) :
    Nat.Coprime (Nat.pow p (e p)) (prodNat (s.map (fun q=>Nat.pow q (e q)))) := by
  apply (Peanlib.Compare.nCoprimeIff _ _).mp
  intro d da db
  have ha := (Peanlib.Compare.nDvdIff _ _).mp da
  have hb := (Peanlib.Compare.nDvdIff _ _).mp db
  have hd0 : d≠0 := by
    intro h
    obtain ⟨k,he⟩ := ha
    have np := powPositiveCF p (e p) (Nat.lt_trans Nat.zero_lt_one (factorPrimeLower p hp))
    rw [h,Nat.zero_mul] at he
    exact Nat.ne_of_gt np he
  by_cases hd1 : d=1
  · exact hd1
  have lprod := cleanFactorsProductValue app product d hd0
  cases hl : cleanPrimeFactorsList d with
  | nil =>
    rw [hl] at lprod
    exact False.elim (hd1 lprod.symm)
  | cons q qs =>
    have hm : q∈cleanPrimeFactorsList d := hl ▸ List.Mem.head qs
    have hq := factorPrimeAtMember base evenLaw advance terminal leastPrime hm
    have hdvd := factorMemberDvdValue app product member hm
    have hqa : q∣Nat.pow p (e p) := dvdTransCF hdvd ha
    have hqb : q∣prodNat (s.map (fun q=>Nat.pow q (e q))) := dvdTransCF hdvd hb
    have h1 : q∣prodNat (List.replicate (e p) p) := (prodReplicateClean _ _) ▸ hqa
    have m1 := primeProductOccurrenceValue app occurs (List.replicate (e p) p) q hq h1 (fun r hr=> (replicateMemValue hr) ▸ hp)
    have ep : q=p := replicateMemValue m1
    have h2 : q∣prodNat (expand e s) := (expandProd e s) ▸ hqb
    have m2 := primeProductOccurrenceValue app occurs (expand e s) q hq h2 (fun r hr=>allp r (expandMem hr))
    exact False.elim (notmem (ep ▸ expandMem m2))

theorem certBlockCoprime (p : Nat) (s : List Nat) (e : Nat → Nat)
    (hp : factorPrime p) (allp : ∀ q∈s, factorPrime q) (notmem : p∉s) :
    Nat.Coprime (Nat.pow p (e p)) (prodNat (s.map (fun q=>Nat.pow q (e q)))) := by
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
  exact bad (blockCoprimeRaw app product member base evenLaw advance terminal leastPrime occurs p s e hp allp notmem)

theorem certPrimeMem {n p : Nat} (hm : p∈cleanPrimeFactorsList n) : factorPrime p := by
  apply primePAValue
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
  exact (primePAFromValue p (factorPrimeAtMember base evenLaw advance terminal leastPrime hm)) reject

theorem evalBlocks {B : Type u} [CommMonoid B] (f : Nat → B)
    (mult : ∀ x y : Nat, Nat.Coprime x y → f (x*y)=f x*f y)
    (hf : f 1=1) (s : List Nat) (e : Nat→Nat) (allp : ∀ p∈s,factorPrime p) (nd : s.Nodup) :
    f (prodNat (s.map (fun p=>Nat.pow p (e p)))) = (s.map (fun p=>f (Nat.pow p (e p)))).prod := by
  induction s with
  | nil => exact hf
  | cons p s ih =>
    have hpair : (p∉s) ∧ s.Nodup := by cases nd with | cons h t => exact ⟨fun hm=>h p hm rfl,t⟩
    have tail : ∀ q∈s,factorPrime q := fun q hq=>allp q (.tail _ hq)
    have cop := certBlockCoprime p s e (allp p (.head _)) tail hpair.1
    change f (Nat.pow p (e p)*prodNat (s.map (fun p=>Nat.pow p (e p)))) = f (Nat.pow p (e p))*(s.map (fun p=>f (Nat.pow p (e p)))).prod
    exact (mult _ _ cop).trans (congrArg (f (Nat.pow p (e p))*·) (ih tail hpair.2))

def factorFold {B : Type u} [CommMonoid B] (n : Nat) (f : Nat→B) : B :=
  ((cleanPrimeFactorsList n).dedup.map (fun p=>f (Nat.pow p (Peanlib.FactorizationView.scalarFactor n p)))).prod

theorem exactNatFactor {B : Type u} [CommMonoid B] (f : Nat→B)
    (h_mult : ∀ x y : Nat, Nat.Coprime x y → f (x*y)=f x*f y) (hf : f 1=1) :
    ∀ {n : Nat}, n≠0 → f n = factorFold n f := by
  intro n hn
  let s := (cleanPrimeFactorsList n).dedup
  let e := Peanlib.FactorizationView.scalarFactor n
  have eq : prodNat (s.map (fun p=>Nat.pow p (e p)))=n := digits_exact_finsupp hn
  have primes : ∀ p∈s,factorPrime p := fun p h=>certPrimeMem ((factorDedupMem _ _).mp h)
  exact (congrArg f eq.symm).trans (evalBlocks f h_mult hf s e primes (factorDedupNodup _))

theorem exactArithFactor {R : Type u} [CommMonoidWithZero R] (f : @ZeroHom Nat R ⟨0⟩ inferInstance)
    (hf : f.toFun 1=1 ∧ ∀ {m n : Nat}, Nat.gcd m n=1 → f.toFun (m*n)=f.toFun m*f.toFun n)
    {n : Nat} (hn : n≠0) : f.toFun n=factorFold n f.toFun :=
  exactNatFactor f.toFun (fun _ _ h=>hf.2 h) hf.1 hn
theorem exactNatFactorZero {n : Nat} {B : Type u} [CommMonoid B] (f : Nat→B)
    (h_mult : ∀ x y : Nat, Nat.Coprime x y → f (x*y)=f x*f y) (hf0 : f 0=1) (hf1 : f 1=1) :
    f n = factorFold n f := by
  by_cases hn : n=0
  · subst n
    unfold factorFold
    rw [cleanFactorsZero]
    exact hf0
  · exact exactNatFactor f h_mult hf1 hn
end Peanlib.ArithFactorization
#print axioms Peanlib.ArithFactorization.blockCoprimeRaw

#print axioms Peanlib.ArithFactorization.exactNatFactor
#print axioms Peanlib.ArithFactorization.exactArithFactor




#print axioms Peanlib.ArithFactorization.exactNatFactorZero

