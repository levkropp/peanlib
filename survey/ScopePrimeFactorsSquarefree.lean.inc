namespace Peanlib.ScopeListSum

abbrev cleanSquarefree := @Squarefree Nat factorMonoid

theorem replicateCountSublist (p : Nat) (l : List Nat) (n : Nat) (h : n≤permCount p l) :
    List.Sublist (List.replicate n p) l := by
  induction l generalizing n with
  | nil =>
    have e := Nat.eq_zero_of_le_zero h
    cases e; exact List.Sublist.slnil
  | cons a l ih =>
    cases n with
    | zero => exact nilSublistValue _
    | succ n =>
      by_cases e : p=a
      · subst a
        change n+1≤(if p=p then permCount p l+1 else permCount p l) at h
        rw [if_pos rfl] at h
        exact List.Sublist.cons_cons p (ih n (Nat.le_of_succ_le_succ h))
      · change n+1≤(if p=a then permCount p l+1 else permCount p l) at h
        rw [if_neg e] at h
        exact List.Sublist.cons a (ih (n+1) h)

theorem sublistCountLe {l r : List Nat} (h : List.Sublist l r) (p : Nat) : permCount p l≤permCount p r := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
    change permCount p _≤(if p=a then permCount p _+1 else permCount p _)
    by_cases e : p=a
    · rw [if_pos e]; exact Nat.le_trans ih (Nat.le_succ _)
    · rw [if_neg e]; exact ih
  | cons_cons a h ih =>
    change (if p=a then permCount p _+1 else permCount p _)≤(if p=a then permCount p _+1 else permCount p _)
    by_cases e : p=a
    · rw [if_pos e,if_pos e]; exact Nat.succ_le_succ ih
    · rw [if_neg e,if_neg e]; exact ih

theorem replicateCountSelf (p n : Nat) : permCount p (List.replicate n p)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if p=p then permCount p (List.replicate n p)+1 else permCount p (List.replicate n p))=n+1
    rw [if_pos rfl]
    exact congrArg Nat.succ ih

theorem cleanNodupCounts (l : List Nat) (h : l.Nodup) (p : Nat) : permCount p l≤1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons a l all rest ih =>
    change (if p=a then permCount p l+1 else permCount p l)≤1
    by_cases e : p=a
    · subst p
      rw [if_pos rfl,permCountZero a l (fun hm=>all a hm rfl)]
    · rw [if_neg e]; exact ih

theorem cleanNodupFromCounts (l : List Nat) (h : ∀ p,permCount p l≤1) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    apply List.Pairwise.cons
    · intro x hm e
      subst x
      have hp := h a
      change (if a=a then permCount a l+1 else permCount a l)≤1 at hp
      rw [if_pos rfl] at hp
      exact Nat.not_le_of_gt (Nat.succ_lt_succ (permCountPos hm)) hp
    · apply ih
      intro p
      have hp := h p
      change (if p=a then permCount p l+1 else permCount p l)≤1 at hp
      by_cases e : p=a
      · rw [if_pos e] at hp; exact Nat.le_trans (Nat.le_succ _) hp
      · rw [if_neg e] at hp; exact hp

theorem squareOfDvd (p x n : Nat) (h : p∣x) (hx : x*x∣n) : p*p∣n := by
  obtain ⟨q,e⟩ := h
  obtain ⟨r,er⟩ := hx
  have reorder : (p*q)*(p*q)=(p*p)*(q*q) := by
    calc
      (p*q)*(p*q) = p*(q*(p*q)) := mulAssoc _ _ _
      _ = p*(p*(q*q)) := congrArg (p*·) ((mulAssoc _ _ _).symm.trans ((congrArg (·*q) (Nat.mul_comm q p)).trans (mulAssoc p q q)))
      _ = (p*p)*(q*q) := (mulAssoc _ _ _).symm
  exact ⟨q*q*r,er.trans ((congrArg (·*r) ((congrArg₂ Nat.mul e e).trans reorder)).trans (mulAssoc _ _ _))⟩

theorem factorSquarefreeCount (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (n p : Nat) (hn : n≠0) (h : cleanSquarefree n) : permCount p (cleanPrimeFactorsList n)≤1 := by
  apply Nat.le_of_not_gt
  intro cnt
  have sub := replicateCountSublist p (cleanPrimeFactorsList n) 2 cnt
  have hm : p∈cleanPrimeFactorsList n := by
    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p _
    apply Decidable.byContradiction
    intro no
    exact Nat.not_lt_of_ge (Nat.le_of_eq (permCountZero p _ no)) (Nat.lt_trans (Nat.zero_lt_succ _) cnt)
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime hm
  have d := sublistProductDvd sub
  have e : prodNat (List.replicate 2 p)=p*p := (prodReplicateClean 2 p).trans (congrArg (·*p) (Nat.one_mul p))
  have d' : p*p∣n := Eq.mp (congrArg₂ (fun x y : Nat=>x∣y) e (cleanFactorsProductValue app product n hn)) d
  exact pp.not_isUnit (h p d')

theorem cleanSquarefreeNonzero {n : Nat} (h : cleanSquarefree n) : n≠0 := by
  intro e; cases e
  have unit := h 0 ⟨0,rfl⟩
  exact Nat.noConfusion ((factorUnitOne 0).mp unit)

theorem factorSquarefreeFromNodupUnit (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw)
    (n x : Nat) (hn : n≠0) (h : (cleanPrimeFactorsList n).Nodup) (dx : x*x∣n) : x=1 := by
  apply Decidable.byContradiction
  intro ne
  have x0 : x≠0 := by
    intro e
    cases e
    obtain ⟨q,hq⟩ := dx
    exact hn (hq.trans (Nat.zero_mul q))
  have xLive : 1<x := by
    cases x with
    | zero => exact False.elim (x0 rfl)
    | succ x =>
      cases x with
      | zero => exact False.elim (ne rfl)
      | succ x => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  let p := cleanMinFac x
  have pp : factorPrime p := primePAValue p (leastPrime x p (minFacLeastValue base evenLaw advance terminal x xLive))
  have pdiv : p*p∣n := squareOfDvd p x n (cleanMinFacDvd x) dx
  have dpow : Nat.pow p 2∣n := Eq.mpr (congrArg (fun t=>t∣n) (congrArg (·*p) (Nat.one_mul p))) pdiv
  obtain ⟨q,e⟩ := dpow
  have hq : q≠0 := by
    intro hq
    exact hn (e.trans ((congrArg (Nat.pow p 2*·) hq).trans (Nat.mul_zero _)))
  have sub := factorSublistMul app product base evenLaw advance terminal leastPrime occurs cancel next sorted (Nat.pow p 2) q hq
  have ep := factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p pp 2
  have hs := Eq.mp (congrArg (fun l=>List.Sublist l (cleanPrimeFactorsList n)) ep)
    (Eq.mpr (congrArg (fun v=>List.Sublist (cleanPrimeFactorsList (Nat.pow p 2)) (cleanPrimeFactorsList v)) e) sub)
  have low := Eq.mp (congrArg (fun t=>t≤permCount p (cleanPrimeFactorsList n)) (replicateCountSelf p 2)) (sublistCountLe hs p)
  exact Nat.not_le_of_gt (show 1<2 from Nat.le_refl _) (Nat.le_trans low (cleanNodupCounts _ h p))

end Peanlib.ScopeListSum

