namespace Peanlib.ScopeListSum

abbrev primeDistinctCard (n : Nat) := (cleanPrimeFactorsList n).dedup.length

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

theorem factorDedupNodup (l : List Nat) : l.dedup.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Pairwise.cons h ih
    · rw [if_neg h]; exact ih

theorem factorDedupSublist (l : List Nat) : List.Sublist l.dedup l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Sublist.cons_cons a ih
    · rw [if_neg h]; exact List.Sublist.cons a ih

theorem factorDedupEqNodup {l : List Nat} (h : l.Nodup) : l.dedup=l := by
  induction h with
  | nil => rfl
  | @cons a l all h ih =>
    rw [factorDedupStep,ih]
    exact if_pos all

theorem factorSublistLengthLe {l r : List Nat} (h : List.Sublist l r) : l.length≤r.length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => exact Nat.le_trans ih (Nat.le_succ _)
  | cons_cons a h ih => exact Nat.succ_le_succ ih

theorem factorSublistEqLength {l r : List Nat} (h : List.Sublist l r) (e : l.length=r.length) : l=r := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    exact False.elim (Nat.not_le_of_gt (Eq.mpr (congrArg (fun t=>_ < t) e) (Nat.lt_succ_self _)) (factorSublistLengthLe h))
  | cons_cons a h ih => exact congrArg (List.cons a) (ih (Nat.succ.inj e))

theorem factorDedupLenNodup {l : List Nat} (h : l.dedup.length=l.length) : l.Nodup :=
  Eq.mp (congrArg List.Nodup (factorSublistEqLength (factorDedupSublist l) h)) (factorDedupNodup l)

theorem factorDedupLenZero (l : List Nat) : l.dedup.length=0 ↔ l.length=0 := by
  cases l with
  | nil => exact Iff.rfl
  | cons a l =>
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := indexOfMem ((factorDedupMem a (a::l)).mpr (List.Mem.head _))
      exact False.elim (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) h)
    · intro h; exact False.elim (Nat.noConfusion h)

theorem factorDistinctZeroIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : primeDistinctCard n=0 ↔ n≤1 := by
  constructor
  · intro h
    cases (factorCardZeroIff z o q n).mp ((factorDedupLenZero _).mp h) with
    | inl e => exact Eq.mpr (congrArg (fun t=>t≤1) e) (Nat.zero_le _)
    | inr e => exact Eq.mpr (congrArg (fun t=>t≤1) e) (Nat.le_refl _)
  · intro h
    apply (factorDedupLenZero _).mpr
    apply (factorCardZeroIff z o q n).mpr
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n => exact False.elim (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h)

theorem factorDistinctPosIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : 0<primeDistinctCard n ↔ 1<n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro contra
    exact Nat.ne_of_gt h ((factorDistinctZeroIff z o q n).mpr contra)
  · intro h
    apply Nat.lt_of_not_ge
    intro contra
    exact Nat.not_le_of_gt h ((factorDistinctZeroIff z o q n).mp (Nat.eq_zero_of_le_zero contra))

theorem factorDedupReplicate (p k : Nat) (hk : k≠0) : (List.replicate k p).dedup=[p] := by
  induction k with
  | zero => exact False.elim (hk rfl)
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (p::List.replicate (k+1) p).dedup=[p]
      rw [factorDedupStep,ih (fun e=>Nat.noConfusion e)]
      exact if_neg (fun h=>h p (List.Mem.head []) rfl)

theorem factorDistinctPrimePow (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (p k : Nat) (hp : factorPrime p) (hk : k≠0) :
    primeDistinctCard (Nat.pow p k)=1 :=
  (congrArg (fun l : List Nat=>l.dedup.length) (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp k)).trans
    (congrArg List.length (factorDedupReplicate p k hk))

theorem factorDedupCountOne (p : Nat) (l : List Nat) (hm : p∈l) : permCount p l.dedup=1 :=
  Nat.le_antisymm (cleanNodupCounts _ (factorDedupNodup l) p) (permCountPos ((factorDedupMem p l).mpr hm))

theorem factorDedupCountZero (p : Nat) (l : List Nat) (hm : p∉l) : permCount p l.dedup=0 :=
  permCountZero p _ (fun h=>hm ((factorDedupMem p l).mp h))

theorem factorDedupPermLen {l r : List Nat} (h : l.Perm r) : l.dedup.length=r.dedup.length := by
  apply permLenValue
  apply permCountComplete
  intro p
  let : Decidable (p∈l) := factorsMemDec p _
  by_cases hl : p∈l
  · exact (factorDedupCountOne p l hl).trans (factorDedupCountOne p r (permMemValue h hl)).symm
  · exact (factorDedupCountZero p l hl).trans (factorDedupCountZero p r (fun hr=>hl (permMemValue h.symm hr))).symm

theorem factorDedupAppendLenDisjoint (l r : List Nat) (h : List.Disjoint l r) :
    (l++r).dedup.length=l.dedup.length+r.dedup.length := by
  have perm : (l++r).dedup.Perm (l.dedup++r.dedup) := by
    apply permCountComplete
    intro p
    let : Decidable (p∈l) := factorsMemDec p _
    let : Decidable (p∈r) := factorsMemDec p _
    have ea := permCountAppend p l.dedup r.dedup
    by_cases hl : p∈l
    · have hr : p∉r := h hl
      exact (factorDedupCountOne p _ (appendMemLeft r hl)).trans
        ((ea.trans ((congrArg₂ Nat.add (factorDedupCountOne p l hl) (factorDedupCountZero p r hr)).trans rfl)).symm)
    · by_cases hr : p∈r
      · exact (factorDedupCountOne p _ (appendMemRight l hr)).trans
          ((ea.trans ((congrArg₂ Nat.add (factorDedupCountZero p l hl) (factorDedupCountOne p r hr)).trans rfl)).symm)
      · have hb : p∉l++r := fun hm=>(memAppendCases hm).elim hl hr
        exact (factorDedupCountZero p _ hb).trans
          ((ea.trans ((congrArg₂ Nat.add (factorDedupCountZero p l hl) (factorDedupCountZero p r hr)).trans rfl)).symm)
  exact (permLenValue perm).trans (factorLengthAppend _ _)

theorem factorDistinctMulCoprime (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (law : FactorCoprimeLaw) (m n : Nat) (h : Nat.Coprime m n) :
    primeDistinctCard (m*n)=primeDistinctCard m+primeDistinctCard n :=
  (factorDedupPermLen (factorPermCoprimeValue app product base evenLaw advance terminal leastPrime occurs cancel law m n h)).trans
    (factorDedupAppendLenDisjoint _ _ (factorDisjointValue app product member base evenLaw advance terminal leastPrime law m n h))

end Peanlib.ScopeListSum

