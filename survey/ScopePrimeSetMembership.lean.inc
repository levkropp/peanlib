namespace Peanlib.ScopeListSum

theorem factorDedupStep (a : Nat) (l : List Nat) :
    (a::l).dedup=(if ∀ y∈l.dedup,a≠y then a::l.dedup else l.dedup) := rfl

theorem factorDedupMem (p : Nat) (l : List Nat) : p∈l.dedup ↔ p∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      constructor
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mp ht)
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mpr ht)
    · rw [if_neg h]
      have ha : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec a _
        apply Decidable.byContradiction
        intro nh
        exact h (fun y hy e=>nh (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      constructor
      · intro hm; exact List.Mem.tail a (ih.mp hm)
      · intro hm
        cases hm with
        | head => exact ha
        | tail _ ht => exact ih.mpr ht


abbrev cleanPrimeSetMem (n p : Nat) := p∈(cleanPrimeFactorsList n).dedup

theorem factorSetMemberFacts (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    {n p : Nat} (h : cleanPrimeSetMem n p) : factorPrime p ∧ p∣n ∧ n≠0 := by
  have hm := (factorDedupMem p (cleanPrimeFactorsList n)).mp h
  exact ⟨factorPrimeAtMember base evenLaw advance terminal leastPrime hm,factorMemberDvdValue app product member hm,factorMemberNonzero hm⟩

theorem factorSetMemberBack (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) {n p : Nat} (hn:n≠0) (hp:factorPrime p) (hd:p∣n) : cleanPrimeSetMem n p :=
  (factorDedupMem p (cleanPrimeFactorsList n)).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hn hp hd)

abbrev SetDvdTransLaw := ∀ a b c : Nat,DvdGraphPA a b→DvdGraphPA b c→DvdGraphPA a c

theorem setDvdValue {d n : Nat} (h:DvdGraphPA d n) : d∣n := by
  let : Decidable (d∣n) := cleanDvdDec d n
  apply Decidable.byContradiction
  intro bad
  apply h
  intro q e
  exact bad ⟨q,e.symm⟩

theorem factorSetBound (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (le : DvdMemberLeLaw) {n p : Nat} (h : cleanPrimeSetMem n p) : p≤n := by
  have hm := (factorDedupMem p (cleanPrimeFactorsList n)).mp h
  exact (nLeIff _ _).mp (le p n (dvdGraphPA (factorMemberDvdValue app product member hm)) (factorMemberNonzero hm))

theorem factorSetNonemptyFromLive (q : RecQuotLaw) (n : Nat) (hn : 1<n) : cleanPrimeSetMem n (cleanMinFac n) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n =>
      apply (factorDedupMem (cleanMinFac (n+2)) (cleanPrimeFactorsList (n+2))).mpr
      exact Eq.mpr (congrArg (fun l=>cleanMinFac (n+2)∈l) (factorRecStepFromPA q n)) (List.Mem.head _)

end Peanlib.ScopeListSum
