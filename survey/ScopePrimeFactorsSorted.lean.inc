namespace Peanlib.ScopeListSum

abbrev MinNextOrderLaw := ∀ n q m p : Nat, LeastFactorPA n m → LeastFactorPA q p → QGraphPA n m q → NLe m p
abbrev LeastPrimeLaw := ∀ n p : Nat, LeastFactorPA n p → PrimePA p
abbrev FactorAdjStep (a b n : Nat) := ∀ i x y, NLt (i+1) n → Cell a b i x → Cell a b (i+1) y → NLe x y
abbrev FactorSortedLaw := ∀ a b n i j x y : Nat, NLt i j → NLt j n → Cell a b i x → Cell a b j y →
    FactorAdjStep a b n → NLe x y

theorem factorAdjacentValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (n a b : Nat)
    (tf : Table a b (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    FactorAdjStep a b (cleanPrimeFactorsList n).length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have iprev := Nat.lt_trans (Nat.lt_succ_self i) il
  have ex := (cellUnique hx (tf i ((nLtIff _ _).mpr iprev))).trans (factorDigit n i iprev)
  have ey := (cellUnique hy (tf (i+1) hi)).trans (factorDigit n (i+1) il)
  have p := next (factorScan n i) (factorScan n (i+1)) _ _
    (minFacLeastValue base evenLaw advance terminal (factorScan n i) (factorScanLive n i iprev))
    (minFacLeastValue base evenLaw advance terminal (factorScan n (i+1)) (factorScanLive n (i+1) il))
    (quotGraphPA (factorScan n i) (cleanMinFac (factorScan n i)))
  exact Eq.mpr (congrArg₂ NLe ex ey) p

theorem factorReadOrder (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n i j : Nat)
    (hij : i<j) (hj : j<(cleanPrimeFactorsList n).length) :
    readNat (cleanPrimeFactorsList n) i≤readNat (cleanPrimeFactorsList n) j := by
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := readNat l
  apply tableExists app f l.length
  intro a no
  apply no
  intro b tf
  exact bad ((nLeIff _ _).mp (sorted a b l.length i j _ _ ((nLtIff _ _).mpr hij) ((nLtIff _ _).mpr hj)
    (tf i ((nLtIff _ _).mpr (Nat.lt_trans hij hj))) (tf j ((nLtIff _ _).mpr hj)) (factorAdjacentValue base evenLaw advance terminal next n a b tf)))

theorem chainFromRead (l : List Nat)
    (h : ∀ i, i+1<l.length → readNat l i≤readNat l (i+1)) : l.IsChain (·≤·) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton _
    | cons b l =>
      exact List.IsChain.cons_cons (h 0 (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
        (ih (fun i hi=>h (i+1) (Nat.succ_lt_succ hi)))

theorem readNatGetClean (l : List Nat) (i : Fin l.length) : readNat l i.val=l.get i := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem factorChainValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    (cleanPrimeFactorsList n).IsChain (·≤·) :=
  chainFromRead _ (fun i hi=>factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) hi)

theorem factorChainTwoValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    (2::cleanPrimeFactorsList n).IsChain (·≤·) := by
  apply chainFromRead
  intro i hi
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    exact Eq.mpr (congrArg (Nat.le 2) (factorDigit n 0 live)) (cleanMinFacLower _ (factorScanLive n 0 live))
  | succ i =>
    exact factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi)

theorem factorChainConsValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (leastPrime : LeastPrimeLaw)
    (n a : Nat) (h : ∀ p, factorPrime p → p∣n → a≤p) :
    (a::cleanPrimeFactorsList n).IsChain (·≤·) := by
  apply chainFromRead
  intro i hi
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    have least := minFacLeastValue base evenLaw advance terminal n (factorScanLive n 0 live)
    have pm := primePAValue _ (leastPrime n _ least)
    exact Eq.mpr (congrArg (Nat.le a) (factorDigit n 0 live)) (h (cleanMinFac n) pm (cleanMinFacDvd n))
  | succ i =>
    exact factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi)

end Peanlib.ScopeListSum
