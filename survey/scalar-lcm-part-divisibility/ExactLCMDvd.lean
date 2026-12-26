import ExactLCMCoprime
import ValMulPAExact
import PowBoundPAExact
import PartDvdArithmetic
namespace Peanlib.LCMProjection
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← instantiateMVars (← Elab.Term.elabType (← `(∀ {p k n:Nat}, factorPrime p → n≠0 → (Nat.pow p k∣n ↔ k≤sf n p))))
  addDecl (.thmDecl {name:=`Peanlib.LCMProjection.powBound,levelParams:=[],type:=t,value:=mkConst `PowBoundPA.StructuralExtra.exact})
  let u ← instantiateMVars (← Elab.Term.elabType (← `(∀ {p a b:Nat} [Fact (factorPrime p)], a≠0 → b≠0 → Peanlib.ValuationView.padicValNat p (a*b)=Peanlib.ValuationView.padicValNat p a+Peanlib.ValuationView.padicValNat p b)))
  addDecl (.thmDecl {name:=`Peanlib.LCMProjection.valMul,levelParams:=[],type:=u,value:=mkConst `ValMulPA.StructuralExtra.exact})

theorem scalarMul {a b p:Nat} (hp:factorPrime p) (ha:a≠0) (hb:b≠0): sf (a*b) p=sf a p+sf b p := by
  have h : Peanlib.MathlibView.prime p := hp
  unfold sf Peanlib.FactorizationView.scalarFactor
  rw [if_pos h,if_pos h,if_pos h]
  exact @valMul p a b ⟨hp⟩ ha hb

theorem gcdNonzero (a b:Nat) (ha:a≠0):Nat.gcd a b≠0 := by
  intro e
  obtain ⟨q,hq⟩:=(gcdGreatest a b).1
  exact ha (hq.trans ((congrArg (·*q) e).trans (Nat.zero_mul _)))

theorem gcdScalarRight (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0) (h:sf b p≤sf a p):
    sf (Nat.gcd a b) p=sf b p := by
  have g:=gcdGreatest a b
  have hg:=gcdNonzero a b ha
  have upper: sf (Nat.gcd a b) p≤sf b p :=
    (powBound hp hb).mp (dvdComposes ((powBound hp hg).mpr (Nat.le_refl _)) g.2.1)
  have lower: sf b p≤sf (Nat.gcd a b) p :=
    (powBound hp hg).mp (g.2.2 _ ((powBound hp ha).mpr h) ((powBound hp hb).mpr (Nat.le_refl _)))
  exact Nat.le_antisymm upper lower

theorem gcdScalarLeft (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0) (h:sf a p≤sf b p):
    sf (Nat.gcd a b) p=sf a p := by
  have g:=gcdGreatest a b
  have hg:=gcdNonzero a b ha
  have upper: sf (Nat.gcd a b) p≤sf a p :=
    (powBound hp ha).mp (dvdComposes ((powBound hp hg).mpr (Nat.le_refl _)) g.1)
  have lower: sf a p≤sf (Nat.gcd a b) p :=
    (powBound hp hg).mp (g.2.2 _ ((powBound hp ha).mpr (Nat.le_refl _)) ((powBound hp hb).mpr h))
  exact Nat.le_antisymm upper lower

theorem lcmScalarSum (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0):
    sf (Nat.gcd a b) p+sf (Nat.lcm a b) p=sf a p+sf b p :=
  (scalarMul hp (gcdNonzero a b ha) (lcmNonzero a b ha hb)).symm.trans
    ((congrArg (fun x=>sf x p) (lcmIdentity a b)).trans (scalarMul hp ha hb))

theorem cancelScalarAdd {a b c:Nat} (h:a+b=a+c): b=c :=
  Nat.le_antisymm (Peanlib.Compare.cancelAdd (Nat.le_of_eq h)) (Peanlib.Compare.cancelAdd (Nat.le_of_eq h.symm))

theorem lcmScalarLeft (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0) (h:sf b p≤sf a p):
    sf (Nat.lcm a b) p=sf a p := by
  have e:=lcmScalarSum a b p hp ha hb
  rw [gcdScalarRight a b p hp ha hb h] at e
  exact cancelScalarAdd (e.trans (Nat.add_comm _ _))
theorem lcmScalarRight (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0) (h:sf a p≤sf b p):
    sf (Nat.lcm a b) p=sf b p := by
  have e:=lcmScalarSum a b p hp ha hb
  rw [gcdScalarLeft a b p hp ha hb h] at e
  exact cancelScalarAdd e

theorem oneDvd (n:Nat): 1∣n := ⟨n,(Nat.one_mul n).symm⟩
theorem coprimePairDvd {a b n:Nat} (c:Nat.Coprime a b) (x:a∣n) (y:b∣n):a*b∣n :=
  (dvdIff _ _).mp (PartDvdReplay.arithmetic a b n ((coprimePlainIff _ _).mpr c) ((dvdIff _ _).mpr x) ((dvdIff _ _).mpr y))

theorem primeAtDedup (n p:Nat) (h:p∈(cleanPrimeFactorsList n).dedup): factorPrime p := by
  let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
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
  exact bad (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp h))

theorem productDvdOfPairwise (l:List Nat) (f:Nat→Nat) (n:Nat) (hn:l.Nodup)
    (hdiv:∀ p∈l,f p∣n) (hcop:∀ p∈l,∀ q∈l,p≠q→Nat.Coprime (f p) (f q)):
    prodNat (l.map f)∣n := by
  induction l with
  | nil=>exact oneDvd _
  | cons p l ih=>
    cases hn with
    | cons hp ht =>
      exact coprimePairDvd
        (coprimeMapRight (f p) l f (fun q hq=>hcop p (.head l) q (.tail p hq) (hp q hq)))
        (hdiv p (.head l))
        (ih ht (fun q hq=>hdiv q (.tail p hq)) (fun x hx y hy hne=>hcop x (.tail p hx) y (.tail p hy) hne))

theorem leftWeightDvd (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0): leftWeight a b p∣a := by
  unfold leftWeight
  by_cases h:sf b p≤sf a p
  · rw [if_pos h,lcmScalarLeft a b p hp ha hb h]
    exact (powBound hp ha).mpr (Nat.le_refl _)
  · rw [if_neg h]
    exact oneDvd _
theorem rightWeightDvd (a b p:Nat) (hp:factorPrime p) (ha:a≠0) (hb:b≠0): rightWeight a b p∣b := by
  unfold rightWeight
  by_cases h:sf b p≤sf a p
  · rw [if_pos h]
    exact oneDvd _
  · rw [if_neg h,lcmScalarRight a b p hp ha hb (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    exact (powBound hp hb).mpr (Nat.le_refl _)
theorem leftWeightsCoprime (a b p q:Nat) (hp:factorPrime p) (hq:factorPrime q) (hne:p≠q):
    Nat.Coprime (leftWeight a b p) (leftWeight a b q) := by
  unfold leftWeight
  by_cases x:sf b p≤sf a p
  · rw [if_pos x]
    by_cases y:sf b q≤sf a q
    · rw [if_pos y]; exact powCoprime _ _ hp hq hne
    · rw [if_neg y]; exact coprimeOneRight _
  · rw [if_neg x]; exact coprimeOneLeft _
theorem rightWeightsCoprime (a b p q:Nat) (hp:factorPrime p) (hq:factorPrime q) (hne:p≠q):
    Nat.Coprime (rightWeight a b p) (rightWeight a b q) := by
  unfold rightWeight
  by_cases x:sf b p≤sf a p
  · rw [if_pos x]; exact coprimeOneLeft _
  · rw [if_neg x]
    by_cases y:sf b q≤sf a q
    · rw [if_pos y]; exact coprimeOneRight _
    · rw [if_neg y]; exact powCoprime _ _ hp hq hne

theorem factorizationLCMLeft_dvd_left (a b:Nat):cleanLeft a b∣a := by
  by_cases ha:a=0
  · subst a; exact dvdToZero _
  by_cases hb:b=0
  · subst b; rw [factorizationLCMLeft_zero_right]; exact oneDvd _
  exact productDvdOfPairwise _ (leftWeight a b) a (factorDedupNodup _)
    (fun p hp=>leftWeightDvd a b p (primeAtDedup _ p hp) ha hb)
    (fun p hp q hq hne=>leftWeightsCoprime a b p q (primeAtDedup _ p hp) (primeAtDedup _ q hq) hne)
theorem factorizationLCMRight_dvd_right (a b:Nat):cleanRight a b∣b := by
  by_cases hb:b=0
  · subst b; exact dvdToZero _
  by_cases ha:a=0
  · subst a; rw [factorizationLCRight_zero_left]; exact oneDvd _
  exact productDvdOfPairwise _ (rightWeight a b) b (factorDedupNodup _)
    (fun p hp=>rightWeightDvd a b p (primeAtDedup _ p hp) ha hb)
    (fun p hp q hq hne=>rightWeightsCoprime a b p q (primeAtDedup _ p hp) (primeAtDedup _ q hq) hne)

theorem twoPowAbove (n:Nat): n<Nat.pow 2 n := by
  induction n with
  | zero=>exact Nat.succ_pos 0
  | succ n ih=>
    let pp:=Nat.pow 2 n
    have hp:0<pp := Nat.pow_pos (by decide)
    have h:pp<pp+pp := by
      have t:=Nat.add_lt_add_left hp pp
      rw [Nat.add_zero] at t
      exact t
    have e:pp*2=pp+pp := (Nat.mul_succ pp 1).trans (congrArg (·+pp) (Nat.mul_one pp))
    change n+1 < pp*2
    exact Nat.lt_of_le_of_lt ih (Eq.mpr (congrArg (fun x=>pp<x) e) h)

theorem dvd_iff_prime_pow_dvd_dvd (n d:Nat):
    d∣n ↔ ∀ p k:Nat, factorPrime p→Nat.pow p k∣d→Nat.pow p k∣n := by
  constructor
  · intro h p k hp hpk
    exact dvdComposes hpk h
  · intro h
    by_cases hn:n=0
    · subst n; exact dvdToZero _
    by_cases hd:d=0
    · subst d
      have hm:2∈(cleanPrimeFactorsList 2).dedup := by
        let : Decidable (2∈(cleanPrimeFactorsList 2).dedup) := factorsMemDec 2 _
        decide
      have hp:factorPrime 2 := primeAtDedup 2 2 hm
      have hpow:Nat.pow 2 n∣n := h 2 n hp (dvdToZero _)
      exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le (twoPowAbove n) (dvdSmaller hpow hn)))
    have v:=digits_exact_finsupp hd
    have q:prodNat ((cleanPrimeFactorsList d).dedup.map (fun p=>Nat.pow p (sf d p)))∣n :=
      productDvdOfPairwise _ _ n (factorDedupNodup _)
      (fun p hp=>h p (sf d p) (primeAtDedup d p hp) ((powBound (primeAtDedup d p hp) hd).mpr (Nat.le_refl _)))
      (fun p hp q hq hne=>powCoprime _ _ (primeAtDedup d p hp) (primeAtDedup d q hq) hne)
    exact Eq.mp (congrArg (fun t=>t∣n) v) q
theorem powDvdMono (p k e:Nat) (h:k≤e): Nat.pow p k∣Nat.pow p e := by
  induction h with
  | refl=>exact ⟨1,(Nat.mul_one _).symm⟩
  | step _ ih=>exact dvdComposes ih ⟨p,rfl⟩

theorem ordProj_dvd_ordProj_iff_dvd {a b:Nat} (ha:a≠0) (hb:b≠0):
    (∀ p:Nat, Nat.pow p (sf a p)∣Nat.pow p (sf b p)) ↔ a∣b := by
  constructor
  · intro h
    apply (dvd_iff_prime_pow_dvd_dvd b a).mpr
    intro p k hp hk
    have he: k≤sf a p := (powBound hp ha).mp hk
    exact dvdComposes (powDvdMono p k (sf a p) he)
      (dvdComposes (h p) ((powBound hp hb).mpr (Nat.le_refl _)))
  · intro h p
    let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p
    by_cases hp:factorPrime p
    · have e:sf a p≤sf b p := (powBound hp hb).mp
        (dvdComposes ((powBound hp ha).mpr (Nat.le_refl _)) h)
      exact powDvdMono p _ _ e
    · have hn:¬Peanlib.MathlibView.prime p:=hp
      have e:sf a p=0 := if_neg hn
      have f:sf b p=0 := if_neg hn
      exact Eq.mpr (congrArg₂ (fun x y=>Nat.pow p x∣Nat.pow p y) e f) (oneDvd 1)
end Peanlib.LCMProjection
#print axioms Peanlib.LCMProjection.factorizationLCMLeft_dvd_left
#print axioms Peanlib.LCMProjection.factorizationLCMRight_dvd_right
#print axioms Peanlib.LCMProjection.dvd_iff_prime_pow_dvd_dvd

#print axioms Peanlib.LCMProjection.ordProj_dvd_ordProj_iff_dvd

#print axioms Peanlib.LCMProjection.powDvdMono
