namespace Peanlib.ScopeListSum

theorem factorCountCoprimeLeft (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (total : FactorPowerTotal) (unique : FactorJointUnique) (law : FactorCoprimeLaw)
    (a b p : Nat) (h : Nat.Coprime a b) (hp : p∈cleanPrimeFactorsList a) :
    Peanlib.FactorizationView.scalarFactor (a*b) p=Peanlib.FactorizationView.scalarFactor a p := by
  have eq := (permCountPerm (factorPermCoprimeValue app product base evenLaw advance terminal leastPrime occurs cancel law a b h) p).trans
    (permCountAppend p (cleanPrimeFactorsList a) (cleanPrimeFactorsList b))
  have z := permCountZero p (cleanPrimeFactorsList b)
    (factorDisjointValue app product member base evenLaw advance terminal leastPrime law a b h hp)
  have count := eq.trans ((congrArg (permCount p (cleanPrimeFactorsList a)+·) z).trans (Nat.add_zero _))
  exact (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique (a*b) p).symm.trans
    (count.trans (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique a p))

theorem factorCountCoprimeRight (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (total : FactorPowerTotal) (unique : FactorJointUnique) (law : FactorCoprimeLaw)
    (a b p : Nat) (h : Nat.Coprime a b) (hp : p∈cleanPrimeFactorsList b) :
    Peanlib.FactorizationView.scalarFactor (a*b) p=Peanlib.FactorizationView.scalarFactor b p := by
  have eq := (permCountPerm (factorPermCoprimeValue app product base evenLaw advance terminal leastPrime occurs cancel law a b h) p).trans
    (permCountAppend p (cleanPrimeFactorsList a) (cleanPrimeFactorsList b))
  have z := permCountZero p (cleanPrimeFactorsList a)
    (fun hx=>factorDisjointValue app product member base evenLaw advance terminal leastPrime law a b h hx hp)
  have count := eq.trans ((congrArg (·+permCount p (cleanPrimeFactorsList b)) z).trans (Nat.zero_add _))
  exact (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique (a*b) p).symm.trans
    (count.trans (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique b p))

end Peanlib.ScopeListSum

