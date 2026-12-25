namespace Peanlib.ScopeListSum

abbrev NoSmallPA (n k : Nat) := ∀ d : Nat, NLt 1 d → NLt d k → DvdGraphPA d n → False
abbrev LeastFactorPA (n m : Nat) := NPair (NLt 1 m) (NPair (DvdGraphPA m n) (NoSmallPA n m))
abbrev PrimePA (p : Nat) := NPair (NLt 1 p) (∀ d : Nat, DvdGraphPA d p → d≠1 → d=p)

abbrev MinBaseLaw := ∀ n : Nat, (DvdGraphPA 2 n → False) → NoSmallPA n 3
abbrev MinEvenLaw := ∀ n : Nat, DvdGraphPA 2 n → LeastFactorPA n 2
abbrev MinAdvanceLaw := ∀ n t : Nat, NoSmallPA n (2*t+1) → (DvdGraphPA (2*t+1) n → False) →
    (DvdGraphPA 2 n → False) → NoSmallPA n ((2*t+1)+2)
abbrev MinTerminalLaw := ∀ n k : Nat, NLt 1 n → NLt 1 k → NLt n (k*k) → NoSmallPA n k → LeastFactorPA n n

theorem noDvdGraph {m n : Nat} (h : ¬ m∣n) : DvdGraphPA m n → False :=
  fun d=>d (fun q e=>h ⟨q,e.symm⟩)

theorem minSearchGoLeast (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (n t fuel : Nat) (h : minFacMeasure n (2*t+1)<fuel) (hn : 2≤n) (hk : 2≤2*t+1)
    (noTwo : ¬ 2∣n) (prior : NoSmallPA n (2*t+1)) :
    LeastFactorPA n (WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) fuel (2*t+1) h) := by
  induction fuel generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    let k := 2*t+1
    change LeastFactorPA n (if h1 : n<k*k then n else
      @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
        (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2)
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]
      exact terminal n k ((nLtIff _ _).mpr hn) ((nLtIff _ _).mpr hk) ((nLtIff _ _).mpr h1) prior
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]
        intro reject
        apply reject ((nLtIff _ _).mpr hk)
        intro reject'
        exact reject' (dvdGraphPA h2) prior
      · rw [dif_neg h2]
        exact ih (t+1) _ (Nat.le_trans hk (Nat.le_add_right k 2))
          (advance n t prior (noDvdGraph h2) (noDvdGraph noTwo))

theorem minFacLeastValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]
    exact evenLaw n (dvdGraphPA h)
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minSearchGoLeast advance terminal n 1 _ _ hn (Nat.le_succ _) h (base n (noDvdGraph h))

theorem factorScanLive (n i : Nat) (hi : i<(cleanPrimeFactorsList n).length) : 2≤factorScan n i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanFactorsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases n with
      | zero =>
        rw [cleanFactorsOne] at hi
        exact False.elim (Nat.not_lt_zero _ hi)
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep] at hi
        cases i with
        | zero => exact h2
        | succ i =>
          exact Eq.mpr (congrArg (Nat.le 2) (factorScanShift (n+2) i))
            (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) i (Nat.lt_of_succ_lt_succ hi))

abbrev FactorLeastRows (a b n : Nat) := ∀ i m : Nat, NLt i n → Cell a b i m → NEx fun q=>LeastFactorPA q m

theorem factorLeastRowsValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (n a b : Nat)
    (tf : Table a b (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    FactorLeastRows a b (cleanPrimeFactorsList n).length := by
  intro i m hi hm reject
  have live := (nLtIff _ _).mp hi
  have eq := (cellUnique hm (tf i hi)).trans (factorDigit n i live)
  exact reject (factorScan n i) (Eq.mpr (congrArg (LeastFactorPA (factorScan n i)) eq)
    (minFacLeastValue base evenLaw advance terminal (factorScan n i) (factorScanLive n i live)))

abbrev FactorPrimeMemberLaw := ∀ a b n i m : Nat, NLt i n → Cell a b i m → FactorLeastRows a b n → PrimePA m

@[instance_reducible] def factorMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev factorPrime (n : Nat) := @Irreducible Nat factorMonoid n
abbrev factorUnit (n : Nat) := @IsUnit Nat factorMonoid n

theorem factorUnitOne (n : Nat) : factorUnit n ↔ n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e : u.val*u.inv=1 := u.val_inv
    have h1 : 0<u.val := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.zero_mul] at e; cases e)
    have h2 : 0<u.inv := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.mul_zero] at e; cases e)
    have le1 : u.val*1≤u.val*u.inv := Nat.mul_le_mul_left u.val h2
    have le2 : u.val≤u.val*u.inv := Eq.mp (congrArg (fun t=>t≤u.val*u.inv) (Nat.mul_one u.val)) le1
    have le : u.val≤1 := Nat.le_trans le2 (Nat.le_of_eq e)
    exact Nat.le_antisymm le h1
  · intro e; cases e
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem primePAValue (p : Nat) (h : PrimePA p) : factorPrime p := by
  have hp : 1<p := by
    apply Decidable.byContradiction
    intro bad
    apply h
    intro lo _
    exact bad ((nLtIff _ _).mp lo)
  constructor
  · intro u; exact Nat.ne_of_gt hp ((factorUnitOne p).mp u)
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((factorUnitOne a).mpr ha)
    · apply Or.inr
      have ae : a=p := by
        apply Decidable.byContradiction
        intro bad
        apply h
        intro _ claim
        exact bad (claim a (dvdGraphPA ⟨b,e⟩) ha)
      have eq : p*b=p*1 := (Eq.mp (congrArg (fun t=>p=t*b) ae) e).symm.trans (Nat.mul_one _).symm
      exact (factorUnitOne b).mpr (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.zero_lt_succ _) hp) eq)

theorem factorPrimeMemberValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (claim : FactorPrimeMemberLaw) {n p : Nat} (h : p∈cleanPrimeFactorsList n) :
    factorPrime p := by
  obtain ⟨i,hi,e⟩ := indexOfMem h
  -- The negative table continuation is discharged separately for each stable
  -- arithmetic component of the exact normalized prime predicate.
  have negPrime : (PrimePA p → False) → False := by
    intro deny
    apply tableExists app (readNat (cleanPrimeFactorsList n)) (cleanPrimeFactorsList n).length
    intro a no
    apply no
    intro b tf
    have cell : Cell a b i p := Eq.mp (congrArg (Cell a b i) e) (tf i ((nLtIff _ _).mpr hi))
    exact deny (claim a b (cleanPrimeFactorsList n).length i p ((nLtIff _ _).mpr hi) cell (factorLeastRowsValue base evenLaw advance terminal n a b tf))
  constructor
  · intro u
    apply negPrime
    intro q
    exact (primePAValue p q).not_isUnit u
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((factorUnitOne a).mpr ha)
    · apply Or.inr
      apply (factorUnitOne b).mpr
      apply Decidable.byContradiction
      intro nb
      apply negPrime
      intro q
      cases (primePAValue p q).isUnit_or_isUnit e with
      | inl u => exact ha ((factorUnitOne a).mp u)
      | inr u => exact nb ((factorUnitOne b).mp u)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem factorPrimeLower (p : Nat) (h : factorPrime p) : 1<p := by
  cases p with
  | zero =>
    cases h.isUnit_or_isUnit (a:=0) (b:=0) rfl with
    | inl u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
    | inr u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
  | succ p =>
    cases p with
    | zero => exact False.elim (h.not_isUnit ((factorUnitOne 1).mpr rfl))
    | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))

end Peanlib.ScopeListSum
