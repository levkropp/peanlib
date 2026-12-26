import RootFactorSupport
import ValuationDivArithmetic
namespace RootExtract.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem nMulShuffle (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
  calc
    _=a*(b*(c*d)) := mulAssoc _ _ _
    _=a*((b*c)*d) := congrArg (a*·) (mulAssoc _ _ _).symm
    _=a*((c*b)*d) := congrArg (fun t=>a*(t*d)) (Nat.mul_comm b c)
    _=a*(c*(b*d)) := congrArg (a*·) (mulAssoc _ _ _)
    _=_ := (mulAssoc _ _ _).symm
theorem nPowMulBase (a b k : Nat) : Nat.pow (a*b) k=Nat.pow a k*Nat.pow b k := by
  induction k with
  | zero=>rfl
  | succ k ih=>change Nat.pow (a*b) k*(a*b)=(Nat.pow a k*a)*(Nat.pow b k*b)
               rw [ih]; exact nMulShuffle _ _ _ _
theorem nPowMulExp (a q k : Nat) : Nat.pow (Nat.pow a q) k=Nat.pow a (q*k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>change Nat.pow (Nat.pow a q) k*Nat.pow a q=Nat.pow a (q*(k+1))
               rw [ih,Nat.mul_succ]; exact (RootExtract.ValuationView.powAdd a (q*k) q).symm
theorem nPosNe (a:Nat) (h:a≠0) : 0<a := by cases a with | zero=>exact False.elim (h rfl) | succ a=>exact Nat.succ_pos _
theorem countMulLaw (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (a b p : Nat) (ha : a≠0) (hb : b≠0) :
    permCount p (cleanPrimeFactorsList (a*b)) = permCount p (cleanPrimeFactorsList a)+permCount p (cleanPrimeFactorsList b) :=
  (permCountPerm (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb) p).trans (permCountAppend p _ _)
theorem countPowLaw (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (a p k:Nat) (ha:a≠0) :
    permCount p (cleanPrimeFactorsList (Nat.pow a k)) = k*permCount p (cleanPrimeFactorsList a) := by
  induction k with
  | zero=>change permCount p (cleanPrimeFactorsList 1)=0*_; rw [cleanFactorsOne,Nat.zero_mul]; rfl
  | succ k ih=>
    change permCount p (cleanPrimeFactorsList (Nat.pow a k*a))=(k+1)*permCount p (cleanPrimeFactorsList a)
    have hpow : Nat.pow a k≠0 := fun e=>Nat.not_lt_zero 0 (Eq.mp (congrArg (fun n=>0<n) e) (Nat.pow_pos (n:=k) (nPosNe a ha)))
    rw [countMulLaw app product base evenLaw advance terminal leastPrime occurs cancel _ _ _ hpow ha, ih, Nat.succ_mul]
theorem certCountMul (a b p : Nat) (ha : a≠0) (hb : b≠0) :
    permCount p (cleanPrimeFactorsList (a*b)) = permCount p (cleanPrimeFactorsList a)+permCount p (cleanPrimeFactorsList b) := by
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
  exact bad (countMulLaw app product base evenLaw advance terminal leastPrime occurs cancel a b p ha hb)
theorem certCountPow (a p k : Nat) (ha:a≠0) :
    permCount p (cleanPrimeFactorsList (Nat.pow a k)) = k*permCount p (cleanPrimeFactorsList a) := by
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
  exact bad (countPowLaw app product base evenLaw advance terminal leastPrime occurs cancel a p k ha)
theorem certCountOtherZero (a b p : Nat) (hg:Nat.gcd a b=1) (h:permCount p (cleanPrimeFactorsList a)≠0) : permCount p (cleanPrimeFactorsList b)=0 := by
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
  let : Decidable (p∈cleanPrimeFactorsList a) := factorsMemDec p _
  let : Decidable (p∈cleanPrimeFactorsList b) := factorsMemDec p _
  have ma : p∈cleanPrimeFactorsList a := Decidable.byContradiction (fun no=>h (permCountZero _ _ no))
  have mb : p∈cleanPrimeFactorsList b := Decidable.byContradiction (fun no=>bad (permCountZero _ _ no))
  have pp:=factorPrimeAtMember base evenLaw advance terminal leastPrime ma
  have ha:=factorMemberDvdValue app product member ma
  have hb:=factorMemberDvdValue app product member mb
  have hd := (RootExtract.Compare.gcdGreatest a b).2.2 p ha hb
  rw [hg] at hd
  exact Nat.not_lt_of_ge (RootExtract.Compare.dvdSmaller hd Nat.noConfusion) (factorPrimeLower p pp)
theorem certProductCount (a:Nat) (ha:a≠0) : a=prodNat ((cleanPrimeFactorsList a).dedup.map (fun p=>Nat.pow p (permCount p (cleanPrimeFactorsList a)))) := by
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
  exact bad ((cleanFactorsProductValue app product a ha).symm.trans (factorCountPowProduct (cleanPrimeFactorsList a)).symm)
theorem rootOfPowerList (k : Nat) (s : List Nat) (e:Nat→Nat) (h : ∀ p∈s, k∣e p) :
    ∃ r, Nat.pow r k = prodNat (s.map (fun p=>Nat.pow p (e p))) := by
  induction s with
  | nil=>exact ⟨1,Nat.one_pow k⟩
  | cons p s ih=>
    obtain ⟨q,hq⟩ := h p (List.Mem.head _)
    obtain ⟨r,hr⟩ := ih (fun z hz=>h z (List.Mem.tail p hz))
    refine ⟨Nat.pow p q*r,?_⟩
    change Nat.pow (Nat.pow p q*r) k = Nat.pow p (e p)*prodNat (s.map (fun p=>Nat.pow p (e p)))
    rw [nPowMulBase,nPowMulExp,hr,hq,Nat.mul_comm q k]
theorem naturalPowerExtractNonzero (a b c k : Nat) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hg:Nat.gcd a b=1) (h:a*b=Nat.pow c k) : ∃ r, a=Nat.pow r k := by
  have each (p:Nat) : k∣permCount p (cleanPrimeFactorsList a) := by
    let u:=permCount p (cleanPrimeFactorsList a)
    let v:=permCount p (cleanPrimeFactorsList b)
    let w:=permCount p (cleanPrimeFactorsList c)
    have e : u+v=k*w := (certCountMul a b p ha hb).symm.trans ((congrArg (fun n=>permCount p (cleanPrimeFactorsList n)) h).trans (certCountPow c p k hc))
    have disj : u≠0 → v=0 := certCountOtherZero a b p hg
    obtain ⟨z,hz⟩ := ValuationDivReplay.arithmetic u v k w e disj
    exact ⟨z,hz.symm⟩
  obtain ⟨r,hr⟩ := rootOfPowerList k (cleanPrimeFactorsList a).dedup (fun p=>permCount p (cleanPrimeFactorsList a)) (fun p _=>each p)
  exact ⟨r,(certProductCount a ha).trans hr.symm⟩
end RootExtract.ScopeListSum
#print axioms RootExtract.ScopeListSum.naturalPowerExtractNonzero
#print axioms RootExtract.ScopeListSum.certCountOtherZero
#print axioms RootExtract.ScopeListSum.rootOfPowerList
