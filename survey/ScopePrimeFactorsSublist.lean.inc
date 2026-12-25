namespace Peanlib.ScopeListSum

def listOrdered : List Nat → Prop
  | [] => True
  | a::l => (∀ x∈l,a≤x) ∧ listOrdered l

theorem orderedFromRead (l : List Nat)
    (h : ∀ i j, i<j → j<l.length → readNat l i≤readNat l j) : listOrdered l := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    constructor
    · intro x hx
      obtain ⟨i,hi,e⟩ := indexOfMem hx
      exact Eq.mp (congrArg (Nat.le a) e) (h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

theorem factorOrdered (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    listOrdered (cleanPrimeFactorsList n) :=
  orderedFromRead _ (fun i j hij hj=>factorReadOrder app base evenLaw advance terminal next sorted n i j hij hj)

theorem orderedHead {a x : Nat} {l : List Nat} (h : listOrdered (a::l)) (hm : x∈a::l) : a≤x := by
  cases hm with
  | head => exact Nat.le_refl _
  | tail _ hm => exact h.1 x hm

theorem nilSublistValue (r : List Nat) : List.Sublist ([] : List Nat) r := by
  induction r with
  | nil => exact List.Sublist.slnil
  | cons x r ih => exact List.Sublist.cons x ih

def cleanSublistDec : (r l : List Nat) → Decidable (List.Sublist l r)
  | [],[] => isTrue List.Sublist.slnil
  | [],_::_ => isFalse (fun h=>nomatch h)
  | b::r,[] => isTrue (nilSublistValue (b::r))
  | b::r,a::l =>
    match cleanSublistDec r (a::l) with
    | isTrue h => isTrue (List.Sublist.cons b h)
    | isFalse nh =>
      match Nat.decEq a b with
      | isFalse ne => isFalse (fun h=>by
        cases h with
        | cons _ hs => exact nh hs
        | cons_cons _ hs => exact ne rfl)
      | isTrue e =>
        match cleanSublistDec r l with
        | isTrue h => isTrue (Eq.mpr (congrArg (fun t=>List.Sublist (t::l) (b::r)) e) (List.Sublist.cons_cons b h))
        | isFalse nh2 => isFalse (fun h=>by
          cases h with
          | cons _ hs => exact nh hs
          | cons_cons _ hs => exact nh2 hs)

theorem permCountAppend (x : Nat) (l r : List Nat) : permCount x (l++r)=permCount x l+permCount x r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    change (if x=a then permCount x (l++r)+1 else permCount x (l++r))=
      (if x=a then permCount x l+1 else permCount x l)+permCount x r
    by_cases e : x=a
    · rw [if_pos e,if_pos e]
      exact (congrArg (·+1) ih).trans ((Nat.add_assoc _ _ _).trans ((congrArg (permCount x l+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm))
    · rw [if_neg e,if_neg e]; exact ih

theorem orderedSublistOfCounts (r l : List Nat) (hr : listOrdered r) (hl : listOrdered l)
    (le : ∀ p,permCount p l≤permCount p r) : List.Sublist l r := by
  induction r generalizing l with
  | nil =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons a l =>
      exact False.elim (Nat.not_lt_of_ge (le a) (permCountPos (List.Mem.head l)))
  | cons b r ih =>
    cases l with
    | nil => exact nilSublistValue _
    | cons a l =>
      by_cases e : a=b
      · subst b
        have tail : ∀ p,permCount p l≤permCount p r := by
          intro p
          have h := le p
          change (if p=a then permCount p l+1 else permCount p l)≤(if p=a then permCount p r+1 else permCount p r) at h
          by_cases ep : p=a
          · rw [if_pos ep,if_pos ep] at h
            exact Nat.le_of_succ_le_succ h
          · rw [if_neg ep,if_neg ep] at h; exact h
        exact List.Sublist.cons_cons a (ih l hr.2 hl.2 tail)
      · cases Nat.lt_or_gt_of_ne e with
        | inl ab =>
          have none : a∉b::r := fun h=>Nat.not_le_of_gt ab (orderedHead hr h)
          exact False.elim (Nat.not_lt_of_ge (Eq.mp (congrArg (Nat.le (permCount a (a::l))) (permCountZero a _ none)) (le a)) (permCountPos (List.Mem.head l)))
        | inr ba =>
          have none : b∉a::l := fun h=>Nat.not_le_of_gt ba (orderedHead hl h)
          have tail : ∀ p,permCount p (a::l)≤permCount p r := by
            intro p
            by_cases ep : p=b
            · subst p
              exact Eq.mpr (congrArg (fun z=>z≤permCount b r) (permCountZero b _ none)) (Nat.zero_le _)
            · have h := le p
              change permCount p (a::l)≤(if p=b then permCount p r+1 else permCount p r) at h
              rw [if_neg ep] at h; exact h
          exact List.Sublist.cons b (ih (a::l) hr.2 hl tail)

theorem factorSublistMul (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw)
    (n k : Nat) (hk : k≠0) : List.Sublist (cleanPrimeFactorsList n) (cleanPrimeFactorsList (n*k)) := by
  by_cases hn : n=0
  · have nil : cleanPrimeFactorsList n=[] := Eq.mp (congrArg (fun t=>cleanPrimeFactorsList t=[]) hn.symm) cleanFactorsZero
    exact Eq.mpr (congrArg (fun l=>List.Sublist l (cleanPrimeFactorsList (n*k))) nil) (nilSublistValue _)
  · apply orderedSublistOfCounts
    · exact factorOrdered app base evenLaw advance terminal next sorted (n*k)
    · exact factorOrdered app base evenLaw advance terminal next sorted n
    · intro p
      have eq := (permCountPerm (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel n k hn hk) p).trans
        (permCountAppend p (cleanPrimeFactorsList n) (cleanPrimeFactorsList k))
      exact Eq.mpr (congrArg (Nat.le (permCount p (cleanPrimeFactorsList n))) eq) (Nat.le_add_right _ _)

end Peanlib.ScopeListSum

