namespace Peanlib.ScopeListSum

abbrev primeCard (n : Nat) := (cleanPrimeFactorsList n).length

theorem factorCardTwoPositive (law : RecQuotLaw) (n : Nat) : 0<primeCard (n+2) := by
  have eq := congrArg List.length (factorRecStepFromPA law n)
  exact Eq.mpr (congrArg (Nat.lt 0) eq) (Nat.zero_lt_succ _)

theorem factorCardZeroIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : primeCard n=0 ↔ n=0 ∨ n=1 := by
  constructor
  · intro h
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n => exact False.elim (Nat.ne_of_gt (factorCardTwoPositive q n) h)
  · intro h
    cases h with
    | inl e => subst n; exact congrArg List.length (factorBaseFromPA 0 z)
    | inr e => subst n; exact congrArg List.length (factorBaseFromPA 1 o)

theorem factorCardPosIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : 0<primeCard n ↔ 1<n := by
  cases n with
  | zero =>
    refine ⟨fun h=>?_,fun h=>False.elim (Nat.not_lt_zero _ h)⟩
    exact False.elim (Nat.ne_of_gt h (congrArg List.length (factorBaseFromPA 0 z)))
  | succ n =>
    cases n with
    | zero =>
      refine ⟨fun h=>?_,fun h=>False.elim (Nat.lt_irrefl _ h)⟩
      exact False.elim (Nat.ne_of_gt h (congrArg List.length (factorBaseFromPA 1 o)))
    | succ n => exact ⟨fun _=>Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)),fun _=>factorCardTwoPositive q n⟩

theorem factorCardPrimeOne (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (p : Nat) (hp : factorPrime p) : primeCard p=1 := by
  have eq := (congrArg cleanPrimeFactorsList (Nat.one_mul p)).symm.trans
    (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp 1)
  exact congrArg List.length eq

theorem factorPrimeOfCardOne (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (z : NLt 1 0→False) (n : Nat) (h : primeCard n=1) : factorPrime n := by
  have n0 : n≠0 := by
    intro e; subst n
    exact Nat.noConfusion ((congrArg List.length (factorBaseFromPA 0 z)).symm.trans h)
  cases eq : cleanPrimeFactorsList n with
  | nil => exact False.elim (Nat.noConfusion ((congrArg List.length eq).symm.trans h))
  | cons a l =>
    cases l with
    | nil =>
      have e := ((cleanFactorsProductValue app product n n0).symm.trans (congrArg prodNat eq)).trans (Nat.mul_one a)
      have mem := Eq.mpr (congrArg (fun r=>a∈r) eq) (List.Mem.head [])
      exact Eq.mpr (congrArg factorPrime e) (factorPrimeAtMember base evenLaw advance terminal leastPrime mem)
    | cons b l =>
      have bad := (congrArg List.length eq).symm.trans h
      exact False.elim (Nat.noConfusion (Nat.succ.inj bad))

theorem factorLengthAppend (l r : List Nat) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem factorCardMul (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (a b : Nat) (ha : a≠0) (hb : b≠0) :
    primeCard (a*b)=primeCard a+primeCard b :=
  (permLenValue (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb)).trans
    (factorLengthAppend (cleanPrimeFactorsList a) (cleanPrimeFactorsList b))

theorem factorCardPow (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (z : NLt 1 0→False) (o : NLt 1 1→False)
    (m k : Nat) : primeCard (Nat.pow m k)=k*primeCard m := by
  by_cases hm : m=0
  · subst m
    have z0 : primeCard 0=0 := congrArg List.length (factorBaseFromPA 0 z)
    have z1 : primeCard 1=0 := congrArg List.length (factorBaseFromPA 1 o)
    cases k with
    | zero => exact z1.trans (Nat.zero_mul _).symm
    | succ k =>
      change primeCard (Nat.pow 0 k*0)=(k+1)*primeCard 0
      exact ((congrArg primeCard (Nat.mul_zero _)).trans z0).trans (((congrArg ((k+1)*·) z0).trans (Nat.mul_zero _)).symm)
  · induction k with
    | zero => exact (congrArg List.length (factorBaseFromPA 1 o)).trans (Nat.zero_mul _).symm
    | succ k ih =>
      have pos : Nat.pow m k≠0 := Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_ne_zero hm))
      exact (factorCardMul app product base evenLaw advance terminal leastPrime occurs cancel (Nat.pow m k) m pos hm).trans
        ((congrArg (·+primeCard m) ih).trans (Nat.succ_mul k (primeCard m)).symm)

end Peanlib.ScopeListSum

