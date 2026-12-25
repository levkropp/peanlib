namespace Peanlib.ScopeListSum

theorem permCountScalarEq (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique) (n p : Nat) :
    permCount p (cleanPrimeFactorsList n)=Peanlib.FactorizationView.scalarFactor n p :=
  (factorCountActual p (cleanPrimeFactorsList n)).symm.trans
    (factorCountValue app product base evenLaw advance terminal leastPrime occurs total unique n p)

theorem factorSquarefreeScalarLe (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (n p : Nat) (h : cleanSquarefree n) : Peanlib.FactorizationView.scalarFactor n p≤1 :=
  Eq.mp (congrArg (fun a : Nat=>a≤1) (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p))
    (factorSquarefreeCount app product base evenLaw advance terminal leastPrime n p (cleanSquarefreeNonzero h) h)

theorem factorSquarefreeScalarOne (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (n p : Nat) (h : cleanSquarefree n) (hp : factorPrime p) (hd : p∣n) :
    Peanlib.FactorizationView.scalarFactor n p=1 := by
  have hm := factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs (cleanSquarefreeNonzero h) hp hd
  have high := factorSquarefreeCount app product base evenLaw advance terminal leastPrime n p (cleanSquarefreeNonzero h) h
  have low := permCountPos hm
  exact (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p).symm.trans (Nat.le_antisymm high low)

theorem factorSquarefreeScalarUnit (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n x : Nat) (hn : n≠0)
    (h : ∀ p,Peanlib.FactorizationView.scalarFactor n p≤1) (hd : x*x∣n) : x=1 := by
  have nodup := cleanNodupFromCounts (cleanPrimeFactorsList n) (fun p=>Eq.mpr
    (congrArg (fun a : Nat=>a≤1) (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p)) (h p))
  exact factorSquarefreeFromNodupUnit app product base evenLaw advance terminal leastPrime occurs cancel next sorted n x hn nodup hd

theorem factorSquarefreeExt (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw)
    (n m : Nat) (hn : cleanSquarefree n) (hm : cleanSquarefree m) (h : ∀ p, factorPrime p → (p∣n ↔ p∣m)) : n=m := by
  have n0 := cleanSquarefreeNonzero hn
  have m0 := cleanSquarefreeNonzero hm
  let l := cleanPrimeFactorsList n
  let r := cleanPrimeFactorsList m
  have c : ∀ p,permCount p l=permCount p r := by
    intro p
    let : Decidable (p∈l) := factorsMemDec p l
    let : Decidable (p∈r) := factorsMemDec p r
    by_cases hl : p∈l
    · have hp := factorPrimeAtMember base evenLaw advance terminal leastPrime hl
      have dr := (h p hp).mp (factorMemberDvdValue app product member hl)
      have hr := factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs m0 hp dr
      have leL := factorSquarefreeCount app product base evenLaw advance terminal leastPrime n p n0 hn
      have leR := factorSquarefreeCount app product base evenLaw advance terminal leastPrime m p m0 hm
      exact (Nat.le_antisymm leL (permCountPos hl)).trans (Nat.le_antisymm leR (permCountPos hr)).symm
    · have hr : p∉r := by
        intro hmem
        have hp := factorPrimeAtMember base evenLaw advance terminal leastPrime hmem
        have dl := (h p hp).mpr (factorMemberDvdValue app product member hmem)
        exact hl (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs n0 hp dl)
      exact (permCountZero p l hl).trans (permCountZero p r hr).symm
  exact (cleanFactorsProductValue app product n n0).symm.trans
    ((prodPermValue (permCountComplete l r c)).trans (cleanFactorsProductValue app product m m0))

end Peanlib.ScopeListSum

