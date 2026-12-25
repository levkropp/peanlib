namespace Peanlib.ScopeListSum

theorem factorScalarExt (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (a b : Nat) (ha : a≠0) (hb : b≠0) (h : ∀ p,Peanlib.FactorizationView.scalarFactor a p=Peanlib.FactorizationView.scalarFactor b p) :
    a=b := by
  have c : ∀ p,permCount p (cleanPrimeFactorsList a)=permCount p (cleanPrimeFactorsList b) := fun p=>
    (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique a p).trans
      ((h p).trans (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique b p).symm)
  exact (cleanFactorsProductValue app product a ha).symm.trans
    ((prodPermValue (permCountComplete _ _ c)).trans (cleanFactorsProductValue app product b hb))

theorem factorScalarPrime (a p : Nat) (hp : factorPrime p) :
    Peanlib.FactorizationView.scalarFactor a p=Peanlib.ValuationView.padicValNat p a := by
  change Peanlib.MathlibView.prime p at hp
  exact if_pos hp

theorem factorScalarNotPrime (a p : Nat) (hp : ¬factorPrime p) :
    Peanlib.FactorizationView.scalarFactor a p=0 := by
  change ¬ Peanlib.MathlibView.prime p at hp
  exact if_neg hp

theorem factorValExt (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (a b : Nat) (ha : a≠0) (hb : b≠0) (h : ∀ p,factorPrime p→Peanlib.ValuationView.padicValNat p a=Peanlib.ValuationView.padicValNat p b) :
    a=b := by
  apply factorScalarExt app product base evenLaw advance terminal leastPrime occurs total unique a b ha hb
  intro p
  let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p
  by_cases hp : factorPrime p
  · exact (factorScalarPrime a p hp).trans ((h p hp).trans (factorScalarPrime b p hp).symm)
  · exact (factorScalarNotPrime a p hp).trans (factorScalarNotPrime b p hp).symm

theorem factorValCountEq (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (b a : Nat) (hp : factorPrime a) : permCount a (cleanPrimeFactorsList b)=Peanlib.ValuationView.padicValNat a b :=
  (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique b a).trans (factorScalarPrime b a hp)

theorem subpermCountLeValue {l r : List Nat} (h : List.Subperm l r) (p : Nat) : permCount p l≤permCount p r := by
  obtain ⟨s,perm,sub⟩ := h
  exact Eq.mp (congrArg (fun v=>v≤permCount p r) (permCountPerm perm p)) (sublistCountLe sub p)

end Peanlib.ScopeListSum

