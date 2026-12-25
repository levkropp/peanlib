namespace Peanlib.ScopeListSum

abbrev MinPrimeLaw := ∀ n m : Nat, LeastFactorPA n m → PrimePA m
abbrev MinSearchLaws := NPair MinBaseLaw (NPair MinEvenLaw (NPair MinAdvanceLaw (NPair MinTerminalLaw MinPrimeLaw)))
abbrev MinFacGraph (n m : Nat) := NPair (n=1 → m=1) (n≠1 → LeastFactorPA n m)
abbrev MinFacUnique := ∀ n m k : Nat, MinFacGraph n m → MinFacGraph n k → m=k
abbrev MinFacTotal := ∀ n : Nat, NEx fun m => MinFacGraph n m

theorem leastFromSearch (laws : MinSearchLaws) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  intro no
  apply laws
  intro base next
  apply next
  intro even next
  apply next
  intro advance next
  apply next
  intro terminal _prime
  exact minFacLeastValue base even advance terminal n hn no

theorem minFacZeroClean : cleanMinFac 0=2 := rfl
theorem minFacOneClean : cleanMinFac 1=1 := rfl

theorem minfacZeroLeast (laws : MinSearchLaws) : LeastFactorPA 0 2 := by
  intro no
  apply laws
  intro _base next
  apply next
  intro even _next
  exact even 0 (fun no => no 0 rfl) no

theorem minFacGraphValue (laws : MinSearchLaws) (n : Nat) : MinFacGraph n (cleanMinFac n) := by
  intro no
  apply no
  · intro h; cases h; exact minFacOneClean
  · intro hn
    cases n with
    | zero => exact Eq.mpr (congrArg (LeastFactorPA 0) minFacZeroClean) (minfacZeroLeast laws)
    | succ n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n => exact leastFromSearch laws _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))

theorem nMinFacIff (laws : MinSearchLaws) (unique : MinFacUnique) (n m : Nat) :
    MinFacGraph n m ↔ cleanMinFac n=m := by
  constructor
  · intro h
    exact unique n (cleanMinFac n) m (minFacGraphValue laws n) h
  · intro h
    exact Eq.mp (congrArg (MinFacGraph n) h) (minFacGraphValue laws n)

end Peanlib.ScopeListSum

