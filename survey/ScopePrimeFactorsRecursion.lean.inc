namespace Peanlib.ScopeListSum

theorem factorBaseFromPA (n : Nat) (h : NLt 1 n → False) : cleanPrimeFactorsList n=[] := by
  apply Decidable.byContradiction
  intro bad
  have live : 0<(cleanPrimeFactorsList n).length := by
    cases eq : cleanPrimeFactorsList n with
    | nil => exact False.elim (bad eq)
    | cons a l => exact Nat.zero_lt_succ _
  exact h ((nLtIff _ _).mpr (factorScanLive n 0 live))

abbrev RecQuotLaw := ∀ n m q : Nat, NLt 1 n → NLt 1 m → QGraphPA n m q → NLt q n

theorem factorRecStepFromPA (law : RecQuotLaw) (n : Nat) :
    cleanPrimeFactorsList (n+2)=cleanMinFac (n+2)::cleanPrimeFactorsList ((n+2)/cleanMinFac (n+2)) := by
  let m := cleanMinFac (n+2)
  let q := (n+2)/m
  have lower : 1<n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  have ml : 1<m := cleanMinFacLower (n+2) lower
  have dec : q<n+2 := (nLtIff _ _).mp (law _ _ _ ((nLtIff _ _).mpr lower)
    ((nLtIff _ _).mpr ml) (quotGraphPA (n+2) m))
  have e := factorsFuel (n+3) (n+2) (Nat.lt_succ_self _)
  rw [factorsGoTwo] at e
  have tail := factorsFuel (n+2) q dec
  exact e.trans (congrArg (List.cons m) tail.symm)

end Peanlib.ScopeListSum

